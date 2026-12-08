#!/usr/bin/env python3
"""
T-0012 Experiment: Van Oorschot-Wiener Distinguished-Point (DP) Negation-Map Pollard Rho
Overhead, Fruitless-Cycle Escape, and Net Speedup on 24-34 Bit Prime-Order E(F_p)
(including public benchmark instances I-001 and I-002 with verified dlog certificates).

Self-contained pure Python 3 (stdlib only). Deterministic for fixed seed.
Prints a compact single-line JSON summary on the final stdout line.
"""

import json
import math
import random
import time


# =============================================================================
# 1. Exact Elliptic Curve Arithmetic & Fast Hasse-Interval Order Verification
# =============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0:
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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return -1 if v == p - 1 else v


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return r if (r * r) % p == n else None
    if legendre(n, p) != 1:
        return None
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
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
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def random_point(a: int, b: int, p: int, rng: random.Random):
    while True:
        x = rng.randrange(p)
        rhs = (pow(x, 3, p) + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            return (x, y)


def hasse_bsgs_prime_order(a: int, b: int, p: int, rng: random.Random):
    """
    Use Shanks-Mestre BSGS in the Hasse interval [p+1-2*sqrt(p), p+1+2*sqrt(p)]
    to find a prime order r = |E(F_p)| if E(F_p) has prime order (r != p).
    Since 4*sqrt(p) < r for all p >= 64, a prime r in the Hasse interval with r*P = O
    provably equals |E(F_p)|.
    """
    P = random_point(a, b, p, rng)
    bound = int(2 * math.isqrt(p)) + 2
    m = int(math.isqrt(2 * bound)) + 1

    # Baby steps: j*P for j = 0..m (store canonical x -> (j, y))
    baby = {}
    cur = None
    for j in range(m + 1):
        if cur is None:
            baby[None] = (j, 0)
        else:
            x, y = cur
            if x not in baby:
                baby[x] = (j, y)
        cur = ec_add(cur, P, a, p)

    step = ec_mul(2 * m, P, a, p)
    Q0 = ec_mul(p + 1, P, a, p)
    # Search Q0 + i*(2m*P) and Q0 - i*(2m*P)
    pos = Q0
    neg = Q0
    candidates = set()
    max_i = (bound // (2 * m)) + 2
    for i in range(max_i + 1):
        for sign_i, pt in ((1, pos), (-1, neg)):
            if pt is None:
                n_cand = p + 1 + sign_i * i * (2 * m)
                candidates.add(n_cand)
            elif pt[0] in baby:
                j, y_b = baby[pt[0]]
                # pt = +/- j*P => (p+1 + sign_i*i*2m -/+ j)*P = O
                if pt[1] == y_b:
                    candidates.add(p + 1 + sign_i * i * (2 * m) - j)
                else:
                    candidates.add(p + 1 + sign_i * i * (2 * m) + j)
        pos = ec_add(pos, step, a, p)
        neg = ec_add(neg, ec_neg(step, p), a, p)

    lo = p + 1 - 2 * math.isqrt(p) - 1
    hi = p + 1 + 2 * math.isqrt(p) + 1
    for r in candidates:
        if lo <= r <= hi and r != p and is_prime(r):
            if ec_mul(r, P, a, p) is None:
                return r, P
    return None, None


def find_prime_order_curve(bits: int, rng: random.Random):
    lo = 1 << (bits - 1)
    hi = (1 << bits) - 1
    while True:
        p = rng.randrange(lo | 1, hi, 2)
        if not is_prime(p):
            continue
        for _ in range(15):
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            r, P = hasse_bsgs_prime_order(a, b, p, rng)
            if r is not None:
                return {"bits": bits, "p": p, "a": a, "b": b, "r": r, "P": P}


# =============================================================================
# 2. Van Oorschot-Wiener Distinguished-Point Pollard Rho:
#    (A) Standard Teske r-adding DP walk
#    (B) Negation-map {P, -P} DP walk with stateless 2-cycle lookahead + short-cycle escape
#    (C) Naive negation-map DP walk (no escape, for fruitless-cycle stall comparison)
# =============================================================================

def make_step_table(P, Q, a: int, p: int, r: int, L: int, rng: random.Random):
    alphas = []
    betas = []
    R_pts = []
    for _ in range(L):
        al = rng.randrange(1, r)
        be = rng.randrange(1, r)
        R = ec_add(ec_mul(al, P, a, p), ec_mul(be, Q, a, p), a, p)
        while R is None:
            al = rng.randrange(1, r)
            be = rng.randrange(1, r)
            R = ec_add(ec_mul(al, P, a, p), ec_mul(be, Q, a, p), a, p)
        alphas.append(al)
        betas.append(be)
        R_pts.append(R)
    return alphas, betas, R_pts


def dp_rho_standard(P, Q, a: int, p: int, r: int, d_bits: int, rng: random.Random, L: int = 32):
    """
    Standard Teske r-adding van Oorschot-Wiener DP Pollard rho.
    Uses exact replay of the two winning trails to measure exact post-collision extra steps.
    """
    alphas, betas, R_pts = make_step_table(P, Q, a, p, r, L, rng)
    mask = (1 << d_bits) - 1
    max_trail = 20 * (1 << d_bits)
    # dp_table[x] = (y, a_val, b_val, start_a, start_b, trail_len)
    dp_table = {}
    ec_ops = 0
    trails_started = 0
    trails_aborted = 0

    def step_fn(X, av, bv):
        idx = ((X[0] * 0x9E3779B9) >> 16) % L
        nx = ec_add(X, R_pts[idx], a, p)
        na = (av + alphas[idx]) % r
        nb = (bv + betas[idx]) % r
        return nx, na, nb

    while True:
        trails_started += 1
        sa = rng.randrange(1, r)
        sb = rng.randrange(1, r)
        X = ec_add(ec_mul(sa, P, a, p), ec_mul(sb, Q, a, p), a, p)
        if X is None:
            continue
        av, bv = sa, sb
        t_len = 0
        while t_len < max_trail:
            X, av, bv = step_fn(X, av, bv)
            ec_ops += 1
            t_len += 1
            if X is None:
                trails_aborted += 1
                break
            if (X[0] & mask) == 0:
                x_dp = X[0]
                if x_dp in dp_table:
                    y_old, a_old, b_old, sa_old, sb_old, len_old = dp_table[x_dp]
                    # Check if same point or opposite point
                    if X[1] == y_old:
                        da = (a_old - av) % r
                        db = (bv - b_old) % r
                    else:
                        da = (a_old + av) % r
                        db = (-bv - b_old) % r
                    if db != 0:
                        k = (da * pow(db, -1, r)) % r
                        assert ec_mul(k, P, a, p) == Q
                        # Compute EXACT post-collision extra steps by replaying the 2 winning trails
                        extra_steps = measure_exact_post_collision(
                            P, Q, a, p, r, sa_old, sb_old, len_old, sa, sb, t_len,
                            alphas, betas, R_pts, L, negation=False
                        )
                        return {
                            "k": k,
                            "ec_ops": ec_ops,
                            "dps_stored": len(dp_table),
                            "trails_started": trails_started,
                            "trails_aborted": trails_aborted,
                            "post_collision_steps": extra_steps,
                            "escapes_2cycle": 0,
                            "escapes_short_cycle": 0,
                        }
                    # Trivial same-trail collision: restart fresh trail
                    break
                else:
                    dp_table[x_dp] = (X[1], av, bv, sa, sb, t_len)
                    break
        else:
            trails_aborted += 1


def dp_rho_negmap(
    P, Q, a: int, p: int, r: int, d_bits: int, rng: random.Random,
    L: int = 32, enable_escape: bool = True, max_total_ops: int = 0
):
    """
    Negation-map {P, -P} equivalence-class van Oorschot-Wiener DP Pollard rho.
    Canonicalizes every point to y <= p//2 (negating (a, b) mod r when y > p//2).
    With enable_escape=True:
      1. Stateless 2-cycle lookahead: after computing X' = X + R_j, if X' was negated
         and h(x(X')) == j (an immediate 2-cycle), deterministically switch to j = (j+1) % L.
         Costs zero extra EC additions on ~98.4% of steps and preserves 100% trail merging!
      2. 8-step short-cycle ring-buffer guard: immediately aborts and restarts trail if a
         fruitless 4/6/8-cycle is entered without wasting 20/theta steps.
    """
    alphas, betas, R_pts = make_step_table(P, Q, a, p, r, L, rng)
    mask = (1 << d_bits) - 1
    half_p = p >> 1
    max_trail = 20 * (1 << d_bits)
    dp_table = {}
    ec_ops = 0
    trails_started = 0
    trails_aborted = 0
    escapes_2cycle = 0
    escapes_short_cycle = 0

    while True:
        if max_total_ops and ec_ops >= max_total_ops:
            return {
                "k": None,
                "stalled": True,
                "ec_ops": ec_ops,
                "dps_stored": len(dp_table),
                "trails_started": trails_started,
                "trails_aborted": trails_aborted,
                "post_collision_steps": -1,
                "escapes_2cycle": escapes_2cycle,
                "escapes_short_cycle": escapes_short_cycle,
            }
        trails_started += 1
        sa = rng.randrange(1, r)
        sb = rng.randrange(1, r)
        X = ec_add(ec_mul(sa, P, a, p), ec_mul(sb, Q, a, p), a, p)
        if X is None:
            continue
        av, bv = sa, sb
        if X[1] > half_p:
            X = (X[0], p - X[1])
            av = (-av) % r
            bv = (-bv) % r
        sa_c, sb_c = av, bv

        recent = [X[0]]
        t_len = 0
        while t_len < max_trail:
            idx = ((X[0] * 0x9E3779B9) >> 16) % L
            nx = ec_add(X, R_pts[idx], a, p)
            ec_ops += 1
            if nx is None:
                trails_aborted += 1
                break
            na = (av + alphas[idx]) % r
            nb = (bv + betas[idx]) % r
            negated = False
            if nx[1] > half_p:
                nx = (nx[0], p - nx[1])
                na = (-na) % r
                nb = (-nb) % r
                negated = True

            # Stateless 2-cycle lookahead escape (Bos-Kleinjung-Lenstra)
            if enable_escape and negated:
                tries = 0
                while (((nx[0] * 0x9E3779B9) >> 16) % L == idx) and tries < 3:
                    escapes_2cycle += 1
                    tries += 1
                    idx = (idx + 1) % L
                    nx = ec_add(X, R_pts[idx], a, p)
                    ec_ops += 1
                    if nx is None:
                        break
                    na = (av + alphas[idx]) % r
                    nb = (bv + betas[idx]) % r
                    negated = False
                    if nx[1] > half_p:
                        nx = (nx[0], p - nx[1])
                        na = (-na) % r
                        nb = (-nb) % r
                        negated = True
                    if not negated:
                        break
                if nx is None:
                    trails_aborted += 1
                    break

            X, av, bv = nx, na, nb
            t_len += 1

            # Short fruitless cycle guard (length <= 8)
            if enable_escape:
                if X[0] in recent:
                    escapes_short_cycle += 1
                    trails_aborted += 1
                    break
                recent.append(X[0])
                if len(recent) > 8:
                    recent.pop(0)

            if (X[0] & mask) == 0:
                x_dp = X[0]
                if x_dp in dp_table:
                    a_old, b_old, sa_old, sb_old, len_old = dp_table[x_dp]
                    # Both points are canonical (same x and same y <= p//2), so X == X_old!
                    da = (a_old - av) % r
                    db = (bv - b_old) % r
                    if db != 0:
                        k = (da * pow(db, -1, r)) % r
                        assert ec_mul(k, P, a, p) == Q
                        extra_steps = measure_exact_post_collision(
                            P, Q, a, p, r, sa_old, sb_old, len_old, sa_c, sb_c, t_len,
                            alphas, betas, R_pts, L, negation=True
                        )
                        return {
                            "k": k,
                            "stalled": False,
                            "ec_ops": ec_ops,
                            "dps_stored": len(dp_table),
                            "trails_started": trails_started,
                            "trails_aborted": trails_aborted,
                            "post_collision_steps": extra_steps,
                            "escapes_2cycle": escapes_2cycle,
                            "escapes_short_cycle": escapes_short_cycle,
                        }
                    break
                else:
                    dp_table[x_dp] = (av, bv, sa_c, sb_c, t_len)
                    break
            if max_total_ops and ec_ops >= max_total_ops:
                break
        else:
            trails_aborted += 1


def measure_exact_post_collision(
    P, Q, a: int, p: int, r: int,
    sa1: int, sb1: int, len1: int,
    sa2: int, sb2: int, len2: int,
    alphas, betas, R_pts, L: int, negation: bool
) -> int:
    """
    Replay the two colliding trails from their start points to find the EXACT first shared
    x-coordinate and return the exact number of post-collision extra steps before hitting the DP.
    """
    half_p = p >> 1

    def replay(sa, sb, length):
        X = ec_add(ec_mul(sa, P, a, p), ec_mul(sb, Q, a, p), a, p)
        if negation and X is not None and X[1] > half_p:
            X = (X[0], p - X[1])
        seq = [X[0] if X is not None else -1]
        for _ in range(length):
            if X is None:
                break
            idx = ((X[0] * 0x9E3779B9) >> 16) % L
            nx = ec_add(X, R_pts[idx], a, p)
            if nx is None:
                break
            if negation:
                negated = False
                if nx[1] > half_p:
                    nx = (nx[0], p - nx[1])
                    negated = True
                if negated:
                    tries = 0
                    while (((nx[0] * 0x9E3779B9) >> 16) % L == idx) and tries < 3:
                        tries += 1
                        idx = (idx + 1) % L
                        nx = ec_add(X, R_pts[idx], a, p)
                        if nx is None:
                            break
                        negated = False
                        if nx[1] > half_p:
                            nx = (nx[0], p - nx[1])
                            negated = True
                        if not negated:
                            break
            X = nx
            seq.append(X[0] if X is not None else -1)
        return seq

    s1 = replay(sa1, sb1, len1)
    s2 = replay(sa2, sb2, len2)
    # Walk backwards from the shared DP at the end to count identical suffix length
    common_tail = 0
    i1, i2 = len(s1) - 1, len(s2) - 1
    while i1 >= 0 and i2 >= 0 and s1[i1] == s2[i2]:
        common_tail += 1
        i1 -= 1
        i2 -= 1
    # Number of extra walk steps taken AFTER first reaching the merge point
    return max(0, common_tail - 1)


# =============================================================================
# 3. Main Benchmark Suite (24-34 bit curves + Public Instances I-001 & I-002)
# =============================================================================

def main():
    t0 = time.time()
    rng = random.Random(20261212)

    # Public platform benchmark instances I-001 (24-bit prime order) and I-002 (30-bit prime subgroup)
    I001 = {
        "id": "I-001", "bits": 24,
        "p": 16417519, "a": 10228913, "b": 11336049, "r": 16411033,
        "P": (652033, 2706993), "Q": (5663872, 15656523),
    }
    I002 = {
        "id": "I-002", "bits": 30,
        "p": 2705429201, "a": 2326774431, "b": 562455903, "r": 676359617,
        "P": (1058556315, 2126765909), "Q": (93185477, 1999083140),
    }

    # Step 1: Solve public instances I-001 and I-002 via escaped DP negation-map rho!
    public_solutions = {}
    for inst, d_opt in ((I001, 6), (I002, 8)):
        sol = dp_rho_negmap(
            inst["P"], inst["Q"], inst["a"], inst["p"], inst["r"], d_opt, rng, enable_escape=True
        )
        assert sol["k"] is not None
        assert ec_mul(sol["k"], inst["P"], inst["a"], inst["p"]) == inst["Q"]
        public_solutions[inst["id"]] = {
            "k": sol["k"],
            "r": inst["r"],
            "d_bits": d_opt,
            "ec_ops": sol["ec_ops"],
            "dps_stored": sol["dps_stored"],
            "post_collision_steps": sol["post_collision_steps"],
            "escapes_2cycle": sol["escapes_2cycle"],
            "verified_kP_eq_Q": True,
        }

    # Step 2: Generate deterministic fresh random prime-order curves at 24, 28, 32, and 34 bits
    c24_rand = find_prime_order_curve(24, rng)
    c28_rand = find_prime_order_curve(28, rng)
    c32_rand = find_prime_order_curve(32, rng)
    c34_rand = find_prime_order_curve(34, rng)

    # Step 3: Naive (unescaped) vs Escaped negation-map stall-rate check on 24-bit I-001 (d=6)
    naive_stalls = 0
    naive_trials = 10
    cap_naive = 25000  # ~7x expected escaped steps on 24-bit
    for _ in range(naive_trials):
        k_true = rng.randrange(2, I001["r"] - 1)
        Qt = ec_mul(k_true, I001["P"], I001["a"], I001["p"])
        res = dp_rho_negmap(
            I001["P"], Qt, I001["a"], I001["p"], I001["r"], 6, rng,
            enable_escape=False, max_total_ops=cap_naive
        )
        if res["stalled"]:
            naive_stalls += 1
    naive_stall_rate = naive_stalls / naive_trials

    # Step 4: Full DP bitmask density sweep (d = 4..10 => theta = 2^-4 .. 2^-10)
    # across 24-bit (I-001 + random 24-bit), 28-bit (random), 30-bit (I-002), and 32-bit (random)
    d_list = [4, 5, 6, 7, 8, 9, 10]
    sweep_curves = [
        ("24bit_I001", I001, 10),
        ("24bit_rand", c24_rand, 10),
        ("28bit_rand", c28_rand, 6),
        ("30bit_I002", I002, 5),
        ("32bit_rand", c32_rand, 3),
    ]

    dp_tables = {}
    all_dlogs_verified = 0
    overall_speedups_opt = []

    for label, curve, n_trials in sweep_curves:
        p, a, r, P = curve["p"], curve["a"], curve["r"], curve["P"]
        theo_std = math.sqrt(math.pi * r / 2.0)
        theo_neg = math.sqrt(math.pi * r / 4.0)
        rows = []
        for d in d_list:
            theta_inv = 1 << d
            std_ops, std_dps, std_post = [], [], []
            neg_ops, neg_dps, neg_post, neg_esc2, neg_esc_s = [], [], [], [], []
            for _ in range(n_trials):
                k_true = rng.randrange(2, r - 1)
                Qt = ec_mul(k_true, P, a, p)
                r_std = dp_rho_standard(P, Qt, a, p, r, d, rng)
                assert r_std["k"] == k_true
                r_neg = dp_rho_negmap(P, Qt, a, p, r, d, rng, enable_escape=True)
                assert r_neg["k"] == k_true
                all_dlogs_verified += 2

                std_ops.append(r_std["ec_ops"])
                std_dps.append(r_std["dps_stored"])
                std_post.append(r_std["post_collision_steps"])

                neg_ops.append(r_neg["ec_ops"])
                neg_dps.append(r_neg["dps_stored"])
                neg_post.append(r_neg["post_collision_steps"])
                neg_esc2.append(r_neg["escapes_2cycle"])
                neg_esc_s.append(r_neg["escapes_short_cycle"])

            m_std_ops = sum(std_ops) / n_trials
            m_neg_ops = sum(neg_ops) / n_trials
            speedup = m_std_ops / m_neg_ops
            if (curve["bits"] <= 24 and d in (5, 6)) or (curve["bits"] >= 28 and d in (7, 8)):
                overall_speedups_opt.append(speedup)

            rows.append({
                "d_bits": d,
                "theta": f"2^-{d}",
                "theo_extra_steps": theta_inv,
                "std_mean_ops": round(m_std_ops, 1),
                "std_mean_dps": round(sum(std_dps) / n_trials, 1),
                "std_mean_post_steps": round(sum(std_post) / n_trials, 1),
                "neg_mean_ops": round(m_neg_ops, 1),
                "neg_mean_dps": round(sum(neg_dps) / n_trials, 1),
                "neg_mean_post_steps": round(sum(neg_post) / n_trials, 1),
                "neg_mean_2cyc_escapes": round(sum(neg_esc2) / n_trials, 1),
                "neg_2cyc_rate_pct": round(100.0 * sum(neg_esc2) / sum(neg_ops), 3),
                "neg_mean_short_escapes": round(sum(neg_esc_s) / n_trials, 2),
                "net_speedup": round(speedup, 4),
                "neg_ops_over_theo_neg": round(m_neg_ops / (theo_neg + theta_inv), 4),
            })
        dp_tables[label] = {
            "bits": curve["bits"],
            "p": p,
            "r": r,
            "trials_per_density": n_trials,
            "theo_std_sqrt_pi_r_2": round(theo_std, 1),
            "theo_neg_sqrt_pi_r_4": round(theo_neg, 1),
            "rows": rows,
        }

    # Step 5: 34-bit scaling point check (d = 9, 2 trials)
    s34_std, s34_neg = [], []
    for _ in range(2):
        k_true = rng.randrange(2, c34_rand["r"] - 1)
        Qt = ec_mul(k_true, c34_rand["P"], c34_rand["a"], c34_rand["p"])
        r_s = dp_rho_standard(c34_rand["P"], Qt, c34_rand["a"], c34_rand["p"], c34_rand["r"], 9, rng)
        r_n = dp_rho_negmap(c34_rand["P"], Qt, c34_rand["a"], c34_rand["p"], c34_rand["r"], 9, rng, enable_escape=True)
        assert r_s["k"] == k_true and r_n["k"] == k_true
        all_dlogs_verified += 2
        s34_std.append(r_s["ec_ops"])
        s34_neg.append(r_n["ec_ops"])
    scale_34bit = {
        "bits": 34, "p": c34_rand["p"], "r": c34_rand["r"], "d_bits": 9,
        "std_mean_ops": round(sum(s34_std) / 2, 1),
        "neg_mean_ops": round(sum(s34_neg) / 2, 1),
        "net_speedup": round(sum(s34_std) / sum(s34_neg), 4),
    }

    mean_opt_speedup = round(sum(overall_speedups_opt) / len(overall_speedups_opt), 4)
    # Check theoretical 2-cycle escape rate ~ 1/(2*L) = 1.5625% on 28/30/32-bit
    esc_rates = [
        row["neg_2cyc_rate_pct"]
        for lbl in ("24bit_I001", "28bit_rand", "30bit_I002", "32bit_rand")
        for row in dp_tables[lbl]["rows"]
    ]
    mean_2cyc_rate_pct = round(sum(esc_rates) / len(esc_rates), 3)

    # Check post-collision overhead grows monotonically with 1/theta on 24bit_I001
    r24 = dp_tables["24bit_I001"]["rows"]
    post_d4 = r24[0]["neg_mean_post_steps"]
    post_d10 = r24[-1]["neg_mean_post_steps"]
    dps_d4 = r24[0]["neg_mean_dps"]
    dps_d10 = r24[-1]["neg_mean_dps"]

    elapsed = round(time.time() - t0, 2)

    checks = {
        "public_I001_solved_and_verified": public_solutions["I-001"]["verified_kP_eq_Q"],
        "public_I002_solved_and_verified": public_solutions["I-002"]["verified_kP_eq_Q"],
        "all_sweep_dlogs_verified": all_dlogs_verified == 2 * (10 + 10 + 6 + 5 + 3) * len(d_list) + 4,
        "naive_negmap_stalls_heavily": naive_stall_rate >= 0.8,
        "escaped_negmap_achieves_near_sqrt2_speedup": 1.20 <= mean_opt_speedup <= 1.65,
        "two_cycle_escape_rate_matches_1_over_2L": abs(mean_2cyc_rate_pct - (100.0 / 64.0)) < 0.25,
        "dp_memory_and_post_collision_tradeoff_confirmed": (dps_d4 > 15 * dps_d10) and (post_d10 > 15 * post_d4),
    }

    out = {
        "ok": all(checks.values()),
        "elapsed_s": elapsed,
        "all_dlogs_verified": all_dlogs_verified,
        "naive_24bit_stall_rate": naive_stall_rate,
        "mean_opt_net_speedup": mean_opt_speedup,
        "mean_2cyc_escape_rate_pct": mean_2cyc_rate_pct,
        "theo_2cyc_rate_pct": round(100.0 / 64.0, 4),
        "checks": checks,
        "public_solutions": public_solutions,
        "scale_34bit": scale_34bit,
        "dp_tables": dp_tables,
    }

    print(f"T-0012 completed in {elapsed}s. Verified {all_dlogs_verified} sweep dlogs + I-001/I-002. All checks: {out['ok']}")
    print(f"Checks: {checks}")
    print(json.dumps(out))


if __name__ == "__main__":
    main()
