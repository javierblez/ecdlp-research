#!/usr/bin/env python3
"""
T-9487 (D-03): Giant-Component & First-Cycle Threshold of 2-Decomposition Factor-Base
Relation Graphs on Prime-Order Elliptic Curves vs Erdos-Renyi G(B, M).

Pure-stdlib, deterministic (SEED=9487):
1. Certifies 6 prime-order short-Weierstrass curves E_{a,b}/F_p across p in [2^15, 2^17]
   via exact Legendre order count + unreduced [r]P = O and [r-1]P = -P.
2. For each curve, constructs the contiguous factor base F of size B = floor(p^(1/3))
   (first B curve points with smallest x >= 1, canonical y <= (p-1)/2) and precomputes
   all C(B, 2) sums P_i + P_j.
3. Streams uniformly random target points R_t = [k_t]P (k_t in [1, r-1]) over 10 seeds
   per curve (60 EC runs total), verifying every added edge satisfies P_i + P_j == +-R_t,
   and records M/B at (a) first cycle, (b) giant component (> B/2 vertices), and (c) full
   spanning connectivity.
4. Compares statistically against matched simple-graph Erdos-Renyi G(B, M) simulations
   (200 runs per curve = 1,200 ER runs total), testing the 20% hypothesis tolerance.

Emits flat, timing-free ECDLP_RESULT_JSON.
"""

import json
import math
import random
import sys
import time

SEED = 9487
EC_SEEDS_PER_CURVE = 10
ER_TRIALS_PER_CURVE = 200

# Six primes spread across [2^15, 2^17] = [32768, 131072]
TARGET_PRIMES = [33013, 45007, 65537, 82003, 104729, 130003]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13):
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


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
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


def ec_mul_unreduced(k: int, P, a: int, p: int):
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), a, p)
    R = None
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        n >>= 1
    return R


def icbrt_floor(n: int) -> int:
    x = int(round(n ** (1.0 / 3.0)))
    while (x + 1) ** 3 <= n:
        x += 1
    while x ** 3 > n:
        x -= 1
    return x


def find_prime_order_curve(p: int, a_start: int):
    """Find a certified prime-order short-Weierstrass curve E_{a,b}/F_p with non-anomalous r != p."""
    # Precompute quadratic character table over F_p for O(p) curve counting
    is_sq = [0] * p
    for y in range(1, (p + 1) // 2):
        is_sq[(y * y) % p] = 2
    is_sq[0] = 1

    for a in range(a_start, a_start + 10):
        for b in range(1, 200):
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            cnt = 1
            for x in range(p):
                cnt += is_sq[(x * x * x + a * x + b) % p]
            if cnt != p and is_prime(cnt):
                # Find generator P (any non-infinity point on prime-order curve)
                P = None
                for x in range(1, p):
                    y = mod_sqrt((x * x * x + a * x + b) % p, p)
                    if y is not None and y != 0:
                        P = (x, min(y, p - y))
                        break
                assert P is not None
                assert ec_mul_unreduced(cnt, P, a, p) is None
                assert ec_mul_unreduced(cnt - 1, P, a, p) == ec_neg(P, p)
                return (p, a, b, cnt, P)
    raise RuntimeError(f"no prime-order curve found for p={p}")


class DSU:
    def __init__(self, n: int):
        self.parent = list(range(n))
        self.size = [1] * n
        self.max_comp = 1
        self.num_comps = n

    def find(self, x: int) -> int:
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def union(self, x: int, y: int) -> bool:
        rx, ry = self.find(x), self.find(y)
        if rx == ry:
            return False
        if self.size[rx] < self.size[ry]:
            rx, ry = ry, rx
        self.parent[ry] = rx
        self.size[rx] += self.size[ry]
        if self.size[rx] > self.max_comp:
            self.max_comp = self.size[rx]
        self.num_comps -= 1
        return True


def simulate_er(B: int, rng: random.Random):
    """Exact simple-graph Erdos-Renyi G(B, M) evolution (uniform distinct edges without replacement)."""
    dsu = DSU(B)
    seen = set()
    m = 0
    m_cycle = None
    m_giant = None
    while dsu.num_comps > 1:
        i = rng.randrange(B)
        j = rng.randrange(B)
        if i == j:
            continue
        if i > j:
            i, j = j, i
        if (i, j) in seen:
            continue
        seen.add((i, j))
        m += 1
        merged = dsu.union(i, j)
        if not merged and m_cycle is None:
            m_cycle = m
        if m_giant is None and 2 * dsu.max_comp > B:
            m_giant = m
    return m_cycle, m_giant, m


def mean_sd(vals):
    mu = sum(vals) / len(vals)
    var = sum((v - mu) ** 2 for v in vals) / max(1, len(vals) - 1)
    return mu, math.sqrt(var)


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    print("=== T-9487: 2-Decomposition Relation Graph Giant-Component Threshold vs Erdos-Renyi ===")

    all_ec_cycle = []
    all_ec_giant = []
    all_ec_conn = []
    all_er_cycle = []
    all_er_giant = []
    all_er_conn = []
    total_edges_verified = 0
    total_targets_streamed = 0
    curves_within_20pct_giant = 0
    curves_within_20pct_cycle = 0

    for idx, p in enumerate(TARGET_PRIMES):
        assert (1 << 15) <= p <= (1 << 17) and is_prime(p)
        p, a, b, r, P = find_prime_order_curve(p, a_start=idx + 1)
        B = icbrt_floor(p)

        # Build contiguous factor base F of size B (smallest x >= 1, canonical y <= (p-1)/2)
        fb = []
        x = 1
        while len(fb) < B:
            y = mod_sqrt((x * x * x + a * x + b) % p, p)
            if y is not None:
                fb.append((x, min(y, p - y)))
            x += 1
        assert len(fb) == B

        # Precompute lookup table of all C(B, 2) sums P_i + P_j keyed by canonical x-coordinate
        # (since R_t == P_i + P_j or -R_t == P_i + P_j iff R_t.x == (P_i + P_j).x)
        sum_table = {}
        for i in range(B):
            Pi = fb[i]
            for j in range(i + 1, B):
                S = ec_add(Pi, fb[j], a, p)
                if S is not None:
                    sum_table.setdefault(S[0], []).append((i, j, S))

        # Precompute full group table pts[k] = [k]P for k = 1..r-1 in O(r) additions
        # (verified against unreduced ec_mul_unreduced at endpoints and random checks)
        pts_x = [0] * r
        pts_y = [0] * r
        cur = P
        for k in range(1, r):
            pts_x[k] = cur[0]
            pts_y[k] = cur[1]
            cur = ec_add(cur, P, a, p)
        assert cur is None  # [r]P == O confirmed!
        # Spot-check 5 random indices against unreduced ec_mul_unreduced
        for _ in range(5):
            kk = rng.randrange(1, r)
            chk = ec_mul_unreduced(kk, P, a, p)
            if chk != (pts_x[kk], pts_y[kk]):
                violations += 1

        # Run 10 seeded EC streaming trials
        ec_cyc_c = []
        ec_gia_c = []
        ec_con_c = []
        for s_idx in range(EC_SEEDS_PER_CURVE):
            srng = random.Random(SEED + idx * 1000 + s_idx)
            dsu = DSU(B)
            seen = set()
            m = 0
            m_cycle = None
            m_giant = None
            while dsu.num_comps > 1:
                kt = srng.randrange(1, r)
                total_targets_streamed += 1
                rx = pts_x[kt]
                bucket = sum_table.get(rx)
                if bucket is None:
                    continue
                ry = pts_y[kt]
                # Add all matching pairs (i, j) where P_i + P_j == +- R_t
                for i, j, S in bucket:
                    # Verify exact relation P_i + P_j == R_t or -R_t
                    if not (S == (rx, ry) or S == (rx, (-ry) % p)):
                        violations += 1
                        continue
                    if (i, j) in seen:
                        continue
                    seen.add((i, j))
                    m += 1
                    total_edges_verified += 1
                    merged = dsu.union(i, j)
                    if not merged and m_cycle is None:
                        m_cycle = m
                    if m_giant is None and 2 * dsu.max_comp > B:
                        m_giant = m
                    if dsu.num_comps == 1:
                        break
            ec_cyc_c.append(m_cycle / B)
            ec_gia_c.append(m_giant / B)
            ec_con_c.append(m / B)

        # Matched Erdos-Renyi G(B, M) simulation (200 trials)
        er_cyc_c = []
        er_gia_c = []
        er_con_c = []
        for t_idx in range(ER_TRIALS_PER_CURVE):
            erng = random.Random(SEED + 50000 + idx * 1000 + t_idx)
            mc, mg, mn = simulate_er(B, erng)
            er_cyc_c.append(mc / B)
            er_gia_c.append(mg / B)
            er_con_c.append(mn / B)

        ec_c_mu, ec_c_sd = mean_sd(ec_cyc_c)
        ec_g_mu, ec_g_sd = mean_sd(ec_gia_c)
        ec_n_mu, ec_n_sd = mean_sd(ec_con_c)
        er_c_mu, er_c_sd = mean_sd(er_cyc_c)
        er_g_mu, er_g_sd = mean_sd(er_gia_c)
        er_n_mu, er_n_sd = mean_sd(er_con_c)

        rel_g = abs(ec_g_mu - er_g_mu) / er_g_mu
        rel_c = abs(ec_c_mu - er_c_mu) / er_c_mu
        if rel_g <= 0.20:
            curves_within_20pct_giant += 1
        if rel_c <= 0.20:
            curves_within_20pct_cycle += 1

        all_ec_cycle.extend(ec_cyc_c)
        all_ec_giant.extend(ec_gia_c)
        all_ec_conn.extend(ec_con_c)
        all_er_cycle.extend(er_cyc_c)
        all_er_giant.extend(er_gia_c)
        all_er_conn.extend(er_con_c)

        print(
            f"  p={p:6d} (a={a}, b={b:2d}, r={r:6d}, B={B:2d}): "
            f"cyc EC={ec_c_mu:.3f} vs ER={er_c_mu:.3f} ({(ec_c_mu/er_c_mu - 1)*100:+.1f}%), "
            f"giant EC={ec_g_mu:.3f} vs ER={er_g_mu:.3f} ({(ec_g_mu/er_g_mu - 1)*100:+.1f}%), "
            f"conn EC={ec_n_mu:.3f} vs ER={er_n_mu:.3f}"
        )

    # Pooled statistics across all 60 EC runs vs 1,200 ER runs
    p_ec_c, sd_ec_c = mean_sd(all_ec_cycle)
    p_ec_g, sd_ec_g = mean_sd(all_ec_giant)
    p_ec_n, sd_ec_n = mean_sd(all_ec_conn)
    p_er_c, sd_er_c = mean_sd(all_er_cycle)
    p_er_g, sd_er_g = mean_sd(all_er_giant)
    p_er_n, sd_er_n = mean_sd(all_er_conn)

    rel_diff_cycle = abs(p_ec_c - p_er_c) / p_er_c
    rel_diff_giant = abs(p_ec_g - p_er_g) / p_er_g
    rel_diff_conn = abs(p_ec_n - p_er_n) / p_er_n

    z_cycle = (p_ec_c - p_er_c) / math.sqrt(sd_ec_c ** 2 / len(all_ec_cycle) + sd_er_c ** 2 / len(all_er_cycle))
    z_giant = (p_ec_g - p_er_g) / math.sqrt(sd_ec_g ** 2 / len(all_ec_giant) + sd_er_g ** 2 / len(all_er_giant))
    z_conn = (p_ec_n - p_er_n) / math.sqrt(sd_ec_n ** 2 / len(all_ec_conn) + sd_er_n ** 2 / len(all_er_conn))

    hypothesis_supported = (rel_diff_cycle <= 0.20) and (rel_diff_giant <= 0.20)

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)
    print(f"\nPooled (60 EC runs vs 1,200 ER runs):")
    print(f"  First cycle M/B : EC={p_ec_c:.4f} (sd={sd_ec_c:.4f}) vs ER={p_er_c:.4f} (sd={sd_er_c:.4f}), rel_diff={rel_diff_cycle*100:.2f}%, z={z_cycle:+.3f}")
    print(f"  Giant (>B/2) M/B: EC={p_ec_g:.4f} (sd={sd_ec_g:.4f}) vs ER={p_er_g:.4f} (sd={sd_er_g:.4f}), rel_diff={rel_diff_giant*100:.2f}%, z={z_giant:+.3f}")
    print(f"  Spanning conn   : EC={p_ec_n:.4f} (sd={sd_ec_n:.4f}) vs ER={p_er_n:.4f} (sd={sd_er_n:.4f}), rel_diff={rel_diff_conn*100:.2f}%, z={z_conn:+.3f}")
    print(f"  Edges verified={total_edges_verified}, Targets streamed={total_targets_streamed}, Supported={hypothesis_supported}, violations={violations}")

    result = {
        "task": "T-9487",
        "seed": SEED,
        "curves_certified": len(TARGET_PRIMES),
        "ec_runs": len(all_ec_giant),
        "er_runs": len(all_er_giant),
        "total_edges_verified": total_edges_verified,
        "total_targets_streamed": total_targets_streamed,
        "pooled_ec_first_cycle_over_B": round(p_ec_c, 4),
        "pooled_er_first_cycle_over_B": round(p_er_c, 4),
        "rel_diff_first_cycle": round(rel_diff_cycle, 4),
        "z_first_cycle": round(z_cycle, 4),
        "pooled_ec_giant_over_B": round(p_ec_g, 4),
        "pooled_er_giant_over_B": round(p_er_g, 4),
        "rel_diff_giant": round(rel_diff_giant, 4),
        "z_giant": round(z_giant, 4),
        "pooled_ec_conn_over_B": round(p_ec_n, 4),
        "pooled_er_conn_over_B": round(p_er_n, 4),
        "rel_diff_conn": round(rel_diff_conn, 4),
        "z_conn": round(z_conn, 4),
        "curves_within_20pct_giant": curves_within_20pct_giant,
        "curves_within_20pct_cycle": curves_within_20pct_cycle,
        "hypothesis_supported": hypothesis_supported,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
