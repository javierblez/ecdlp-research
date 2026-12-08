#!/usr/bin/env python3
"""
T-0001 Reproducible Benchmark & Structural Verification Suite
General ECDLP over prime fields E/F_p : y^2 = x^3 + ax + b, prime-order subgroup <P> of order r.

Self-contained Python 3 standard-library implementation.
Runs 5 verifiable experiments:
  1. Generic Pollard rho (Teske r-adding) vs negation-map {P, -P} scaling across 14-24b
     random curves (including cofactor h > 1) + exact verification on I-001 (24b) and I-002 (32b, h=4).
  2. Branch R1: Semaev S_3 identity verification, small-x factor-base decomposition rates vs
     Poisson prediction, and exact piecewise optimal exponent table beta(m, tau) & MITM barrier.
  3. Branch R2: Smart-Satoh-Araki p-adic attack on constructed anomalous curves (r = p) vs
     exact p-adic lifting obstruction on non-anomalous curves (r != p), plus embedding-degree audit.
  4. Branch R3: Exact additive energy E(F_B) of coordinate-defined small-x factor bases vs
     uniform random symmetric controls in Z/rZ.
  5. Concrete secp256k1 (T-0032) applicability audit: CM discriminant -3, GLV order-6 eigenvalue
     verification, non-anomalous check, and embedding-degree lower bound.

Final stdout line is a single compact JSON object matching reproduce.expected.
"""

import json
import math
import random
import time
from collections import Counter


# ---------------------------------------------------------------------------
# Number theory & prime-field elliptic curve primitives
# ---------------------------------------------------------------------------

def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small_primes:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    # Deterministic for n < 3.3e24 with these bases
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
    r = pow(a, (p - 1) >> 1, p)
    return 1 if r == 1 else -1


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) >> 2, p)
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) >> 1, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def factor_int(n: int) -> dict:
    """Exact prime factorization for integers up to ~64 bits via trial division + Pollard rho."""
    factors = {}
    def add_f(f):
        factors[f] = factors.get(f, 0) + 1

    d = 2
    while d * d <= n and d < 10000:
        while n % d == 0:
            add_f(d)
            n //= d
        d += 1 if d == 2 else 2

    def pollard_rho_int(m: int) -> int:
        if m % 2 == 0:
            return 2
        for c in range(1, 200):
            x = 2
            y = 2
            g = 1
            while g == 1:
                x = (x * x + c) % m
                y = (y * y + c) % m
                y = (y * y + c) % m
                g = math.gcd(abs(x - y), m)
            if g < m:
                return g
        # fallback trial
        d2 = 10001
        while d2 * d2 <= m:
            if m % d2 == 0:
                return d2
            d2 += 2
        return m

    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_probable_prime(m):
            add_f(m)
        else:
            f = pollard_rho_int(m)
            stack.append(f)
            stack.append(m // f)
    return factors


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
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k: int, P, a: int, p: int):
    if k == 0 or P is None:
        return None
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def ec_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def random_point(a: int, b: int, p: int, rng: random.Random):
    while True:
        x = rng.randrange(p)
        rhs = (x * x * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None:
            if rng.getrandbits(1):
                y = (-y) % p
            return (x, y)


def point_order_bsgs_hasse(a: int, b: int, p: int, rng: random.Random) -> int:
    """
    Compute exact #E(F_p) via Mestre-Schoof BSGS in the Hasse interval [p+1-2*sqrt(p), p+1+2*sqrt(p)].
    Fast for primes up to ~40 bits.
    """
    bound = int(2 * math.isqrt(p)) + 2
    lo = max(1, p + 1 - bound)
    hi = p + 1 + bound
    m = math.isqrt(hi - lo) + 2

    def candidates_for_curve(a_c, b_c):
        # Intersection of candidate orders from random points
        cands = None
        for _ in range(12):
            P = random_point(a_c, b_c, p, rng)
            # Baby steps: j*P for j in 0..m-1
            table = {}
            cur = None
            for j in range(m):
                if cur not in table:
                    table[cur] = j
                cur = ec_add(cur, P, a_c, p)
            # Giant steps: (lo + i*m)*P
            step = ec_neg(ec_mul(m, P, a_c, p), p)
            base = ec_mul(lo, P, a_c, p)
            # We want k in [lo, hi] with k*P = O => (lo + i*m)*P = j*P => (lo + i*m - j)*P = O
            # Actually: base + i*(m*P) = -j*P => (lo + i*m + j)*P = O
            step_pos = ec_mul(m, P, a_c, p)
            cur_g = base
            found_k = []
            max_i = (hi - lo) // m + 2
            for i in range(max_i + 1):
                neg_g = ec_neg(cur_g, p)
                if neg_g in table:
                    k = lo + i * m + table[neg_g]
                    if lo <= k <= hi:
                        found_k.append(k)
                cur_g = ec_add(cur_g, step_pos, a_c, p)
            if not found_k:
                continue
            # Expand found multiples of ord(P) in [lo, hi]
            # Find exact ord(P) from smallest found_k
            ord_p = min(found_k)
            for f in factor_int(ord_p):
                while ord_p % f == 0 and ec_mul(ord_p // f, P, a_c, p) is None:
                    ord_p //= f
            first = ((lo + ord_p - 1) // ord_p) * ord_p
            pts = set(range(first, hi + 1, ord_p))
            cands = pts if cands is None else (cands & pts)
            if len(cands) == 1:
                return next(iter(cands))
        return cands

    # Try E; if ambiguous, intersect with quadratic twist E' (order 2p+2 - #E)
    res = candidates_for_curve(a, b)
    if isinstance(res, int):
        return res
    # Find non-residue d for quadratic twist
    d = 2
    while legendre(d, p) != -1:
        d += 1
    a_tw = (a * d * d) % p
    b_tw = (b * d * d * d) % p
    res_tw = candidates_for_curve(a_tw, b_tw)
    if isinstance(res_tw, int):
        return 2 * p + 2 - res_tw
    if res is not None and res_tw is not None:
        inter = res & {2 * p + 2 - x for x in res_tw}
        if len(inter) == 1:
            return next(iter(inter))
    # Exact fallback for small p
    total = 1
    for x in range(p):
        total += 1 + legendre(x * x * x + a * x + b, p)
    return total


def generate_prime(bits: int, rng: random.Random) -> int:
    while True:
        cand = rng.getrandbits(bits) | (1 << (bits - 1)) | 1
        if cand > 3 and is_probable_prime(cand):
            return cand


def generate_curve_instance(bits: int, rng: random.Random, require_cofactor: bool = False):
    """Generate a random admissible prime-field curve E/F_p with prime subgroup order r."""
    p = generate_prime(bits, rng)
    while True:
        a = rng.randrange(p)
        b = rng.randrange(p)
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        order = point_order_bsgs_hasse(a, b, p, rng)
        facs = factor_int(order)
        r = max(facs.keys())
        h = order // r
        if require_cofactor:
            if h < 2 or h > 16 or r < (1 << (bits - 4)):
                continue
        else:
            if h != 1:
                continue
        # Find generator P of order r
        P = None
        for _ in range(50):
            cand = random_point(a, b, p, rng)
            P = ec_mul(h, cand, a, p)
            if P is not None and ec_mul(r, P, a, p) is None:
                break
        if P is None:
            continue
        n_true = rng.randrange(1, r)
        Q = ec_mul(n_true, P, a, p)
        return {
            "p": p, "a": a, "b": b, "order": order, "r": r, "h": h,
            "P": P, "Q": Q, "n_true": n_true,
        }


# ---------------------------------------------------------------------------
# Experiment 1: Generic Pollard rho (raw vs negation-map) with exact op counts
# ---------------------------------------------------------------------------

def pollard_rho_dp(P, Q, a: int, p: int, r: int, use_negation: bool, seed: int, num_steps: int = 20):
    """
    Distinguished-point Teske r-adding Pollard rho on <P> (raw) or <P>/{+-1} (negation map).
    Uses exact table storage (theta=1 for small r <= 2^24, or DP mask for larger r) to measure
    exact collision steps cleanly without Floyd/Brent constant overhead.
    """
    rng = random.Random(seed)
    steps = []
    for _ in range(num_steps):
        u = rng.randrange(r)
        v = rng.randrange(r)
        M = ec_add(ec_mul(u, P, a, p), ec_mul(v, Q, a, p), a, p)
        steps.append((M, u, v))

    # Choose DP mask: exact storage for r < 2^25 (so we measure pure birthday collision constant),
    # sparse DP mask for larger r (like 32-bit I-002).
    if r < (1 << 25):
        dp_mask = 0
    else:
        dp_bits = max(0, (r.bit_length() // 4) - 2)
        dp_mask = (1 << dp_bits) - 1

    table = {}
    group_ops = 0
    field_muls = 0
    field_invs = 0
    fruitless_escapes = 0

    def canon(pt, u, v):
        if pt is None:
            return None, u, v, 1
        x, y = pt
        if use_negation and y > (p - 1) // 2:
            return (x, p - y), (-u) % r, (-v) % r, -1
        return pt, u, v, 1

    def step_fn(cur, u, v):
        """Memoryless Teske r-adding step; with Wiener-Zuccherato lookahead when use_negation=True."""
        nonlocal group_ops, field_muls, field_invs, fruitless_escapes
        idx = (cur[0] % num_steps) if cur is not None else 0
        M, du, dv = steps[idx]
        raw_nxt = ec_add(cur, M, a, p)
        group_ops += 1
        field_invs += 1
        field_muls += 3
        nu = (u + du) % r
        nv = (v + dv) % r
        nxt, nu, nv, flipped = canon(raw_nxt, nu, nv)

        # Memoryless 2-cycle avoidance: a 2-cycle occurs iff flipped == -1 and nxt[0] % num_steps == idx
        if use_negation and flipped == -1 and nxt is not None and (nxt[0] % num_steps) == idx:
            fruitless_escapes += 1
            # Deterministic memoryless fallback: double cur
            raw_dbl = ec_add(cur, cur, a, p)
            group_ops += 1
            field_invs += 1
            field_muls += 4
            nxt, nu, nv, _ = canon(raw_dbl, (2 * u) % r, (2 * v) % r)
        return nxt, nu, nv

    # Maximum steps without seeing a distinguished point before assuming a higher-order fruitless cycle
    max_no_dp = 20 * (dp_mask + 1) if dp_mask > 0 else (20 * math.isqrt(r) + 5000)

    for walk_idx in range(400):
        u = rng.randrange(r)
        v = rng.randrange(r)
        cur = ec_add(ec_mul(u, P, a, p), ec_mul(v, Q, a, p), a, p)
        cur, u, v, _ = canon(cur, u, v)
        steps_since_dp = 0
        walk_len = 0
        max_walk = 20 * math.isqrt(r) + 5000

        while walk_len < max_walk:
            if cur is not None:
                key = cur[0] if use_negation else cur
                if (cur[0] & dp_mask) == 0:
                    steps_since_dp = 0
                    if key in table:
                        u0, v0 = table[key]
                        for sign in ((1, -1) if use_negation else (1,)):
                            dv = (v - sign * v0) % r
                            if dv != 0:
                                n_cand = ((sign * u0 - u) * pow(dv, -1, r)) % r
                                if ec_mul(n_cand, P, a, p) == Q:
                                    return {
                                        "n": n_cand,
                                        "group_ops": group_ops,
                                        "field_muls": field_muls,
                                        "field_invs": field_invs,
                                        "fruitless_escapes": fruitless_escapes,
                                        "dp_mask": dp_mask,
                                        "table_size": len(table),
                                    }
                        # Fruitless collision (e.g. same trajectory or 4-cycle) -> restart walk
                        break
                    table[key] = (u, v)
                else:
                    steps_since_dp += 1
                    if steps_since_dp > max_no_dp:
                        fruitless_escapes += 1
                        break

            cur, u, v = step_fn(cur, u, v)
            walk_len += 1

    raise RuntimeError("Pollard rho failed to converge within walk budget")


def run_experiment_1():
    rng = random.Random(20260001)
    bit_lengths = [14, 16, 18, 20, 22, 24]
    samples_per_bits = 40
    rows = []
    xs_log_r = []
    ys_raw = []
    ys_neg = []

    for bits in bit_lengths:
        raw_ratios = []
        neg_ratios = []
        raw_ops_list = []
        neg_ops_list = []
        r_vals = []
        cofactor_count = 0

        for j in range(samples_per_bits):
            req_cof = (j >= samples_per_bits - 10)  # 10 cofactor h>1 curves per bit-length
            inst = generate_curve_instance(bits, rng, require_cofactor=req_cof)
            if inst["h"] > 1:
                cofactor_count += 1
            r = inst["r"]
            sqrt_r = math.sqrt(r)

            res_raw = pollard_rho_dp(inst["P"], inst["Q"], inst["a"], inst["p"], r, False, seed=1000 * bits + j)
            res_neg = pollard_rho_dp(inst["P"], inst["Q"], inst["a"], inst["p"], r, True, seed=2000 * bits + j)
            assert res_raw["n"] == inst["n_true"]
            assert res_neg["n"] == inst["n_true"]

            raw_ratios.append(res_raw["group_ops"] / sqrt_r)
            neg_ratios.append(res_neg["group_ops"] / sqrt_r)
            raw_ops_list.append(res_raw["group_ops"])
            neg_ops_list.append(res_neg["group_ops"])
            r_vals.append(r)

            xs_log_r.append(math.log(r))
            ys_raw.append(math.log(max(1, res_raw["group_ops"])))
            ys_neg.append(math.log(max(1, res_neg["group_ops"])))

        rows.append({
            "bits": bits,
            "samples": samples_per_bits,
            "cofactor_samples": cofactor_count,
            "mean_r": round(sum(r_vals) / len(r_vals), 1),
            "mean_raw_ops": round(sum(raw_ops_list) / len(raw_ops_list), 2),
            "mean_neg_ops": round(sum(neg_ops_list) / len(neg_ops_list), 2),
            "mean_raw_over_sqrt_r": round(sum(raw_ratios) / len(raw_ratios), 4),
            "mean_neg_over_sqrt_r": round(sum(neg_ratios) / len(neg_ratios), 4),
            "empirical_speedup": round((sum(raw_ops_list) / sum(neg_ops_list)), 4),
        })

    def ols_slope(xs, ys):
        mx = sum(xs) / len(xs)
        my = sum(ys) / len(ys)
        num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
        den = sum((x - mx) ** 2 for x in xs)
        return num / den

    slope_raw = ols_slope(xs_log_r, ys_raw)
    slope_neg = ols_slope(xs_log_r, ys_neg)
    overall_raw_c = sum(r["mean_raw_over_sqrt_r"] for r in rows) / len(rows)
    overall_neg_c = sum(r["mean_neg_over_sqrt_r"] for r in rows) / len(rows)

    # Verify official desk test instances I-001 (24-bit, h=1) and I-002 (32-bit, h=4)
    desk_instances = [
        {
            "id": "I-001", "p": 16417519, "a": 10228913, "b": 11336049,
            "P": (652033, 2706993), "Q": (5663872, 15656523), "r": 16411033, "h": 1,
        },
        {
            "id": "I-002", "p": 2705429201, "a": 2326774431, "b": 562455903,
            "P": (1058556315, 2126765909), "Q": (93185477, 1999083140), "r": 676359617, "h": 4,
        },
    ]
    desk_results = []
    for inst in desk_instances:
        t0 = time.perf_counter()
        res = pollard_rho_dp(inst["P"], inst["Q"], inst["a"], inst["p"], inst["r"], True, seed=314159)
        dt = time.perf_counter() - t0
        assert ec_mul(res["n"], inst["P"], inst["a"], inst["p"]) == inst["Q"]
        desk_results.append({
            "id": inst["id"],
            "r": inst["r"],
            "h": inst["h"],
            "n_recovered": res["n"],
            "verified": True,
            "group_ops": res["group_ops"],
            "ops_over_sqrt_r": round(res["group_ops"] / math.sqrt(inst["r"]), 4),
            "elapsed_s": round(dt, 4),
        })

    return {
        "rows": rows,
        "ols_slope_raw": round(slope_raw, 4),
        "ols_slope_neg": round(slope_neg, 4),
        "mean_c_raw": round(overall_raw_c, 4),
        "theory_c_raw": round(math.sqrt(math.pi / 2), 4),
        "mean_c_neg": round(overall_neg_c, 4),
        "theory_c_neg": round(math.sqrt(math.pi / 4), 4),
        "mean_neg_speedup": round(overall_raw_c / overall_neg_c, 4),
        "theory_neg_speedup": round(math.sqrt(2.0), 4),
        "desk_instances": desk_results,
    }


# ---------------------------------------------------------------------------
# Experiment 2: Branch R1 (Semaev S_3 identity, decomposition rates, beta(m,tau))
# ---------------------------------------------------------------------------

def semaev_S3(x1: int, x2: int, x3: int, a: int, b: int, p: int) -> int:
    t1 = ((x1 - x2) * (x1 - x2) % p) * (x3 * x3 % p) % p
    t2 = 2 * (((x1 + x2) * (x1 * x2 + a) + 2 * b) % p) * x3 % p
    t3 = ((x1 * x2 - a) * (x1 * x2 - a) - 4 * b * (x1 + x2)) % p
    return (t1 - t2 + t3) % p


def beta_optimal(m: int, tau: float) -> float:
    """Exact piecewise optimal work exponent beta(m, tau) for m-sum index calculus with O~(m B^2) LA."""
    if tau <= 1.0 / m:
        return 2.0 * (1.0 + tau) / (m + 1.0)
    return 1.0 / m + tau


def tau_critical(m: int):
    if m == 2:
        return -0.25  # impossible for tau >= 0
    if m == 3:
        return 0.0
    if m == 4:
        return 0.25
    return (m - 2.0) / (2.0 * m)


def run_experiment_2():
    rng = random.Random(20260002)
    decomp_rows = []
    total_s3_checked = 0
    total_s3_zero = 0

    for bits in (14, 16, 18):
        inst = generate_curve_instance(bits, rng, require_cofactor=False)
        p, a, b, r, P = inst["p"], inst["a"], inst["b"], inst["r"], inst["P"]

        # Build small-x factor base with K distinct x-coordinates (K ~ 0.6 * sqrt(r/2))
        K = max(20, int(0.55 * math.sqrt(r / 2.0)))
        fb_pts = []
        x = 0
        while len(fb_pts) < K and x < p:
            rhs = (x * x * x + a * x + b) % p
            y = tonelli_shanks(rhs, p)
            if y is not None:
                if y > (p - 1) // 2:
                    y = p - y
                fb_pts.append((x, y))
            x += 1
        K = len(fb_pts)

        # Build lookup of all 2-sums x-coordinates from fb_pts (both signs)
        hit_x = {}
        for i in range(K):
            Pi = fb_pts[i]
            # 2*Pi
            dbl = ec_add(Pi, Pi, a, p)
            if dbl is not None and dbl[0] not in hit_x:
                hit_x[dbl[0]] = (Pi[0], Pi[0])
            for j in range(i + 1, K):
                Pj = fb_pts[j]
                s1 = ec_add(Pi, Pj, a, p)
                if s1 is not None and s1[0] not in hit_x:
                    hit_x[s1[0]] = (Pi[0], Pj[0])
                s2 = ec_add(Pi, ec_neg(Pj, p), a, p)
                if s2 is not None and s2[0] not in hit_x:
                    hit_x[s2[0]] = (Pi[0], Pj[0])

        # Test 2000 random target points R = k*P
        n_trials = 2000
        hits = 0
        for _ in range(n_trials):
            k = rng.randrange(1, r)
            R = ec_mul(k, P, a, p)
            if R[0] in hit_x:
                hits += 1
                x1, x2 = hit_x[R[0]]
                total_s3_checked += 1
                if semaev_S3(x1, x2, R[0], a, b, p) == 0:
                    total_s3_zero += 1

        emp_rho = hits / n_trials
        pred_rho = 1.0 - math.exp(-(2.0 * K * K) / (r - 1))
        decomp_rows.append({
            "bits": bits,
            "r": r,
            "K_xcoords": K,
            "trials": n_trials,
            "hits": hits,
            "empirical_rho": round(emp_rho, 4),
            "poisson_pred_rho": round(pred_rho, 4),
            "ratio_emp_to_pred": round(emp_rho / pred_rho, 4),
        })

    # Compute exact piecewise threshold table and MITM barrier for m = 2..8
    threshold_table = []
    for m in range(2, 9):
        tc = tau_critical(m)
        mitm_floor_exp = (1.0 + (m // 2)) / m
        mitm_ceil_exp = (1.0 + ((m + 1) // 2)) / m
        threshold_table.append({
            "m": m,
            "tau_crit": round(tc, 4),
            "beta_at_tau_0": round(beta_optimal(m, 0.0), 4),
            "beta_at_tau_1_over_m": round(beta_optimal(m, 1.0 / m), 4),
            "mitm_best_exp": round(mitm_floor_exp, 4),
            "mitm_ceil_exp": round(mitm_ceil_exp, 4),
            "mitm_beats_sqrt_r": (mitm_floor_exp < 0.5),
        })

    return {
        "s3_identity_checked": total_s3_checked,
        "s3_identity_all_zero": (total_s3_checked > 0 and total_s3_checked == total_s3_zero),
        "decomp_rows": decomp_rows,
        "threshold_table": threshold_table,
    }


# ---------------------------------------------------------------------------
# Experiment 3: Branch R2 (p-adic anomalous vs non-anomalous obstruction + embedding degree)
# ---------------------------------------------------------------------------

def ec_add_mod_p2(P, Q, a: int, p2: int):
    """Affine addition over Z/p^2Z; raises ValueError if denominator is divisible by p (i.e. sum is O mod p)."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and y1 == y2:
        num = (3 * x1 * x1 + a) % p2
        den = (2 * y1) % p2
    else:
        num = (y2 - y1) % p2
        den = (x2 - x1) % p2
    if math.gcd(den, p2) != 1:
        return None  # signals reduction to O mod p (handled carefully in projective below)
    lam = (num * pow(den, -1, p2)) % p2
    x3 = (lam * lam - x1 - x2) % p2
    y3 = (lam * (x1 - x3) - y1) % p2
    return (x3, y3)


def ec_add_proj_mod(P, Q, a: int, b: int, mod: int):
    """
    Complete projective addition formulas (Renes-Costello-Batina 2016) over Z/mod Z
    for short Weierstrass y^2*Z = x^3 + a*x*Z^2 + b*Z^3. Valid for ALL pairs including O
    and points reducing to O mod p, with ZERO divisions!
    """
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    b3 = (3 * b) % mod
    t0 = (X1 * X2) % mod
    t1 = (Y1 * Y2) % mod
    t2 = (Z1 * Z2) % mod
    t3 = (X1 + Y1) % mod
    t4 = (X2 + Y2) % mod
    t3 = (t3 * t4) % mod
    t4 = (t0 + t1) % mod
    t3 = (t3 - t4) % mod
    t4 = (X1 + Z1) % mod
    t5 = (X2 + Z2) % mod
    t4 = (t4 * t5) % mod
    t5 = (t0 + t2) % mod
    t4 = (t4 - t5) % mod
    t5 = (Y1 + Z1) % mod
    X3 = (Y2 + Z2) % mod
    t5 = (t5 * X3) % mod
    X3 = (t1 + t2) % mod
    t5 = (t5 - X3) % mod
    Z3 = (a * t4) % mod
    X3 = (b3 * t2) % mod
    Z3 = (X3 + Z3) % mod
    X3 = (t1 - Z3) % mod
    Z3 = (t1 + Z3) % mod
    Y3 = (X3 * Z3) % mod
    t1 = (t0 + t0) % mod
    t1 = (t1 + t0) % mod
    t2 = (a * t2) % mod
    t4 = (b3 * t4) % mod
    t1 = (t1 + t2) % mod
    t2 = (t0 - t2) % mod
    t2 = (a * t2) % mod
    t4 = (t4 + t2) % mod
    t0 = (t1 * t4) % mod
    Y3 = (Y3 + t0) % mod
    t0 = (t5 * t4) % mod
    X3 = (t3 * X3) % mod
    X3 = (X3 - t0) % mod
    t0 = (t3 * t1) % mod
    Z3 = (t5 * Z3) % mod
    Z3 = (Z3 + t0) % mod
    return (X3, Y3, Z3)


def ec_mul_proj_mod(k: int, P, a: int, b: int, mod: int):
    R = (0, 1, 0)
    Q = P
    while k:
        if k & 1:
            R = ec_add_proj_mod(R, Q, a, b, mod)
        Q = ec_add_proj_mod(Q, Q, a, b, mod)
        k >>= 1
    return R


def lift_point_mod_p2(P, a_lift: int, b_lift: int, p: int, x_pert: int = 0):
    """Hensel-lift affine P=(x0,y0) on E/F_p to E(Z/p^2Z) with x = x0 + x_pert*p."""
    p2 = p * p
    x0, y0 = P
    x = (x0 + x_pert * p) % p2
    rhs = (x * x * x + a_lift * x + b_lift) % p2
    # y = y0 + t*p => y^2 = y0^2 + 2*y0*t*p = rhs (mod p^2)
    diff = (rhs - y0 * y0) % p2
    assert diff % p == 0
    t = ((diff // p) * pow(2 * y0, -1, p)) % p
    y = (y0 + t * p) % p2
    assert (y * y - (x * x * x + a_lift * x + b_lift)) % p2 == 0
    return (x, y, 1)


def formal_log_mod_p(R_proj, p: int) -> int:
    """For R = (X, Y, Z) reducing to O mod p (so p | X and p | Z, p !| Y), return (-X/Y)/p mod p."""
    X, Y, Z = R_proj
    assert X % p == 0 and Z % p == 0 and Y % p != 0
    return ((-(X // p)) * pow(Y % p, -1, p)) % p


def find_anomalous_curve(bits: int, rng: random.Random):
    """Find an anomalous elliptic curve (#E(F_p) = p) over a prime of given bit size."""
    p = generate_prime(bits, rng)
    while True:
        a = rng.randrange(p)
        b = rng.randrange(p)
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        order = point_order_bsgs_hasse(a, b, p, rng)
        if order == p:
            P = random_point(a, b, p, rng)
            if P is not None:
                return p, a, b, P


def multiplicative_order(base: int, mod_r: int) -> int:
    """Compute exact multiplicative order of base mod prime mod_r."""
    if base % mod_r == 0:
        return 0
    order = mod_r - 1
    facs = factor_int(order)
    for q in facs:
        while order % q == 0 and pow(base, order // q, mod_r) == 1:
            order //= q
    return order


def run_experiment_3():
    rng = random.Random(20260003)

    # 3A. Anomalous curve: Smart-Satoh-Araki exact O(log p) recovery
    anom_trials = 5
    anom_success = 0
    anom_examples = []
    for t_idx in range(anom_trials):
        p, a, b, P = find_anomalous_curve(14, rng)
        n_true = rng.randrange(1, p)
        Q = ec_mul(n_true, P, a, p)
        # Choose an arbitrary non-canonical lift to Z/p^2Z (perturbing b by p avoids canonical lift degeneracy)
        a_l = (a + p * (1 + t_idx)) % (p * p)
        b_l = (b + p * (2 + t_idx)) % (p * p)
        P_l = lift_point_mod_p2(P, a_l, b_l, p, x_pert=0)
        Q_l = lift_point_mod_p2(Q, a_l, b_l, p, x_pert=3)
        pP = ec_mul_proj_mod(p, P_l, a_l, b_l, p * p)
        pQ = ec_mul_proj_mod(p, Q_l, a_l, b_l, p * p)
        lp = formal_log_mod_p(pP, p)
        lq = formal_log_mod_p(pQ, p)
        if lp == 0:
            # Retry with another lift if accidentally canonical
            a_l = (a_l + p) % (p * p)
            P_l = lift_point_mod_p2(P, a_l, b_l, p, x_pert=0)
            Q_l = lift_point_mod_p2(Q, a_l, b_l, p, x_pert=3)
            pP = ec_mul_proj_mod(p, P_l, a_l, b_l, p * p)
            pQ = ec_mul_proj_mod(p, Q_l, a_l, b_l, p * p)
            lp = formal_log_mod_p(pP, p)
            lq = formal_log_mod_p(pQ, p)
        n_rec = (lq * pow(lp, -1, p)) % p
        if n_rec == n_true:
            anom_success += 1
        if t_idx < 2:
            anom_examples.append({"p": p, "n_true": n_true, "n_recovered": n_rec, "match": n_rec == n_true})

    # 3B. Non-anomalous curves (r != p): prove lifting perturbation orthogonality & exact torsion-lift annihilation
    non_anom_inst = generate_curve_instance(16, rng, require_cofactor=False)
    p, a, b, r = non_anom_inst["p"], non_anom_inst["a"], non_anom_inst["b"], non_anom_inst["r"]
    assert r != p
    P, Q, n_true = non_anom_inst["P"], non_anom_inst["Q"], non_anom_inst["n_true"]
    p2 = p * p
    a_l, b_l = a, b
    P_l0 = lift_point_mod_p2(P, a_l, b_l, p, x_pert=1)
    rP0 = ec_mul_proj_mod(r, P_l0, a_l, b_l, p2)
    lp0 = formal_log_mod_p(rP0, p)

    # Sweep Q lift x_pert = 0..9: observe formal_log([r]Q_lift) varies linearly with x_pert mod p!
    q_logs = []
    ratios = []
    for dx in range(10):
        Q_ld = lift_point_mod_p2(Q, a_l, b_l, p, x_pert=dx)
        rQd = ec_mul_proj_mod(r, Q_ld, a_l, b_l, p2)
        lq = formal_log_mod_p(rQd, p)
        q_logs.append(lq)
        if lp0 != 0:
            ratios.append((lq * pow(lp0, -1, p)) % p)

    # Verify exact linearity of q_logs in dx mod p: delta = (q_logs[1] - q_logs[0]) mod p
    delta = (q_logs[1] - q_logs[0]) % p
    linear_exact = all((q_logs[i] - (q_logs[0] + i * delta)) % p == 0 for i in range(10))
    distinct_ratios = len(set(ratios))

    # Construct exact r-torsion lifts P_tor, Q_tor in E(Z/p^2Z) by solving linear equation formal_log([r]lift(dx)) = 0 mod p
    P_l1 = lift_point_mod_p2(P, a_l, b_l, p, x_pert=2)
    lp1 = formal_log_mod_p(ec_mul_proj_mod(r, P_l1, a_l, b_l, p2), p)
    dp_slope = (lp1 - lp0) % p
    dx_P_tor = (1 - lp0 * pow(dp_slope, -1, p)) % p
    dx_Q_tor = (-q_logs[0] * pow(delta, -1, p)) % p
    P_tor = lift_point_mod_p2(P, a_l, b_l, p, x_pert=dx_P_tor)
    Q_tor = lift_point_mod_p2(Q, a_l, b_l, p, x_pert=dx_Q_tor)
    log_rP_tor = formal_log_mod_p(ec_mul_proj_mod(r, P_tor, a_l, b_l, p2), p)
    log_rQ_tor = formal_log_mod_p(ec_mul_proj_mod(r, Q_tor, a_l, b_l, p2), p)

    # 3C. Embedding degree k = ord_r(p) across 30 random prime-order curves + desk instances I-001..I-004
    emb_ratios = []
    for _ in range(30):
        c = generate_curve_instance(18, rng, require_cofactor=False)
        k = multiplicative_order(c["p"], c["r"])
        emb_ratios.append(k / (c["r"] - 1))
    emb_ratios.sort()

    desk_emb = []
    for iid, ip, ir in [
        ("I-001", 16417519, 16411033),
        ("I-002", 2705429201, 676359617),
        ("I-003", 754188828643, 754189915343),
        ("I-004", 162565009918319, 162565010571311),
    ]:
        k = multiplicative_order(ip, ir)
        desk_emb.append({
            "id": iid,
            "r": ir,
            "k": k,
            "k_over_r_minus_1": round(k / (ir - 1), 4),
        })

    return {
        "anomalous_success_rate": f"{anom_success}/{anom_trials}",
        "anomalous_all_recovered": (anom_success == anom_trials),
        "anomalous_examples": anom_examples,
        "non_anomalous_obstruction": {
            "p": p, "r": r, "n_true": n_true,
            "q_log_linear_in_lift_perturbation": linear_exact,
            "distinct_ratios_over_10_lifts": distinct_ratios,
            "torsion_lift_rP_log_zero": (log_rP_tor == 0),
            "torsion_lift_rQ_log_zero": (log_rQ_tor == 0),
        },
        "embedding_degree_random_30": {
            "min_k_over_r_minus_1": round(emb_ratios[0], 4),
            "median_k_over_r_minus_1": round(emb_ratios[len(emb_ratios) // 2], 4),
            "max_k_over_r_minus_1": round(emb_ratios[-1], 4),
        },
        "desk_embedding_degrees": desk_emb,
    }


# ---------------------------------------------------------------------------
# Experiment 4: Branch R3 (Additive energy of small-x factor bases vs random controls)
# ---------------------------------------------------------------------------

def additive_energy_curve(pts, a: int, p: int) -> int:
    counts = Counter()
    B = len(pts)
    for i in range(B):
        Pi = pts[i]
        s_diag = ec_add(Pi, Pi, a, p)
        counts[s_diag] += 1
        for j in range(i + 1, B):
            s = ec_add(Pi, pts[j], a, p)
            counts[s] += 2
    return sum(c * c for c in counts.values())


def additive_energy_zn(elems, r: int) -> int:
    counts = Counter()
    B = len(elems)
    for i in range(B):
        ei = elems[i]
        counts[(ei + ei) % r] += 1
        for j in range(i + 1, B):
            counts[(ei + elems[j]) % r] += 2
    return sum(c * c for c in counts.values())


def run_experiment_4():
    rng = random.Random(20260004)
    rows = []
    for bits in (14, 16, 18):
        inst = generate_curve_instance(bits, rng, require_cofactor=False)
        p, a, b, r = inst["p"], inst["a"], inst["b"], inst["r"]
        # Target symmetric factor base size B = 2*K with B ~ 3.6 * r^(1/3) so excess (B^2-B)^2/(r-1) has strong SNR
        K_target = min(180, max(45, int(1.8 * (r ** (1.0 / 3.0)))))
        fb_pts = []
        x = 0
        while len(fb_pts) < 2 * K_target and x < p:
            rhs = (x * x * x + a * x + b) % p
            y = tonelli_shanks(rhs, p)
            if y is not None and y != 0:
                fb_pts.append((x, y))
                fb_pts.append((x, p - y))
            x += 1
        B = len(fb_pts)
        K = B // 2

        E_curve = additive_energy_curve(fb_pts, a, p)
        # Analytical baseline for uniform symmetric subset of size B in Z/rZ \ {0}:
        # Trivial term = 3*B^2 - 3*B, random excess ~ (B^2 - B)^2 / (r - 1)
        E_triv = 3 * B * B - 3 * B
        E_excess_pred = ((B * B - B) ** 2) / (r - 1)
        E_pred = E_triv + E_excess_pred

        # Monte Carlo control: 5 random symmetric subsets of Z/rZ \ {0} of exact size B = 2K
        ctrl_Es = []
        half_r = (r - 1) // 2
        for _ in range(5):
            chosen = rng.sample(range(1, half_r + 1), K)
            sym_set = chosen + [r - z for z in chosen]
            ctrl_Es.append(additive_energy_zn(sym_set, r))
        E_ctrl_mean = sum(ctrl_Es) / len(ctrl_Es)

        rows.append({
            "bits": bits,
            "r": r,
            "B": B,
            "E_curve": E_curve,
            "E_random_ctrl_mean": round(E_ctrl_mean, 1),
            "E_analytic_pred": round(E_pred, 1),
            "excess_ratio_curve_to_pred": round((E_curve - E_triv) / E_excess_pred, 4),
            "excess_ratio_ctrl_to_pred": round((E_ctrl_mean - E_triv) / E_excess_pred, 4),
        })

    return {"rows": rows}


# ---------------------------------------------------------------------------
# Experiment 5: Concrete secp256k1 (T-0032) applicability audit
# ---------------------------------------------------------------------------

def run_experiment_5():
    p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
    a = 0
    b = 7
    r = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
    Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
    G = (Gx, Gy)

    assert is_probable_prime(p)
    assert is_probable_prime(r)
    assert ec_on_curve(G, a, b, p)
    assert ec_mul(r, G, a, p) is None

    # Trace of Frobenius t = p + 1 - r and CM discriminant 4p - t^2 = 3 * c^2
    t = p + 1 - r
    D_abs = 4 * p - t * t
    assert D_abs % 3 == 0
    c_sq = D_abs // 3
    c = math.isqrt(c_sq)
    cm_disc_neg3 = (c * c == c_sq)

    # GLV endomorphism phi(x, y) = (beta*x, y) = [lambda](x, y)
    beta = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
    lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
    assert pow(beta, 3, p) == 1 and beta != 1
    assert pow(lam, 3, r) == 1 and lam != 1
    phi_G = ((beta * Gx) % p, Gy)
    lam_G = ec_mul(lam, G, a, p)
    glv_verified = (phi_G == lam_G)

    # Check non-anomalous & embedding degree lower bound (p^k != 1 mod r for all 1 <= k <= 5000)
    non_anomalous = (p != r)
    pk = 1
    emb_gt_5000 = True
    for k in range(1, 5001):
        pk = (pk * p) % r
        if pk == 1:
            emb_gt_5000 = False
            break

    log2_r = math.log2(r)
    raw_rho_log2 = 0.5 * math.log2(math.pi * r / 2.0)
    neg_rho_log2 = 0.5 * math.log2(math.pi * r / 4.0)
    glv6_rho_log2 = 0.5 * math.log2(math.pi * r / 12.0)

    return {
        "p_prime": True,
        "r_prime": True,
        "G_order_r_verified": True,
        "non_anomalous": non_anomalous,
        "cm_discriminant_minus_3_verified": cm_disc_neg3,
        "glv_order6_endomorphism_verified": glv_verified,
        "embedding_degree_gt_5000": emb_gt_5000,
        "log2_r": round(log2_r, 4),
        "baseline_raw_rho_log2_ops": round(raw_rho_log2, 4),
        "baseline_neg_rho_log2_ops": round(neg_rho_log2, 4),
        "baseline_glv6_rho_log2_ops": round(glv6_rho_log2, 4),
        "r1_m4_tau_crit_bits": round(0.25 * log2_r, 2),
        "r1_m5_tau_crit_bits": round(0.30 * log2_r, 2),
    }


def main():
    t_start = time.perf_counter()
    exp1 = run_experiment_1()
    exp2 = run_experiment_2()
    exp3 = run_experiment_3()
    exp4 = run_experiment_4()
    exp5 = run_experiment_5()
    elapsed = round(time.perf_counter() - t_start, 3)

    summary = {
        "ok": True,
        "elapsed_s": elapsed,
        "exp1_ols_slope_raw": exp1["ols_slope_raw"],
        "exp1_ols_slope_neg": exp1["ols_slope_neg"],
        "exp1_neg_speedup": exp1["mean_neg_speedup"],
        "exp1_desk_verified": all(d["verified"] for d in exp1["desk_instances"]),
        "exp2_s3_all_zero": exp2["s3_identity_all_zero"],
        "exp2_mitm_never_beats_sqrt_r": all(not row["mitm_beats_sqrt_r"] for row in exp2["threshold_table"]),
        "exp3_anomalous_all_recovered": exp3["anomalous_all_recovered"],
        "exp3_non_anomalous_linear_lift_obstruction": exp3["non_anomalous_obstruction"]["q_log_linear_in_lift_perturbation"],
        "exp3_torsion_lift_annihilated": (
            exp3["non_anomalous_obstruction"]["torsion_lift_rP_log_zero"]
            and exp3["non_anomalous_obstruction"]["torsion_lift_rQ_log_zero"]
        ),
        "exp4_mean_excess_ratio": round(
            sum(r["excess_ratio_curve_to_pred"] for r in exp4["rows"]) / len(exp4["rows"]), 4
        ),
        "exp5_secp256k1_verified": (
            exp5["G_order_r_verified"]
            and exp5["cm_discriminant_minus_3_verified"]
            and exp5["glv_order6_endomorphism_verified"]
            and exp5["embedding_degree_gt_5000"]
        ),
        "details": {
            "exp1": exp1,
            "exp2": exp2,
            "exp3": exp3,
            "exp4": exp4,
            "exp5": exp5,
        },
    }
    print(json.dumps(summary, indent=2))
    # Final stdout line: compact single-line JSON matching reproduce.expected
    final_line = {k: v for k, v in summary.items() if k != "details"}
    print(json.dumps(final_line, separators=(",", ":")))


if __name__ == "__main__":
    main()
