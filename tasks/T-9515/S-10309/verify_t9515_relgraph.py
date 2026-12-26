#!/usr/bin/env python3
r"""
T-9515 Verifier: Empirical test of 2-sum factor-base relation-graph cycle threshold
for solving ECDLP on certified prime-order curves E/F_p (p in [1009, 3001], M in {40, 80, 120}).

Pure Python standard library only. Deterministic (SEED = 9515).
Certifies prime order r via exact Legendre character sum + UNREDUCED [r]P = O.
Verifies 100% of recovered discrete logs via UNREDUCED [n]P = Q (never k %= r).
"""

import json
import math
import random
import statistics
import sys
import time

SEED = 9515
M_VALUES = (40, 80, 120)
TRIALS_PER_CELL = 15
SYNTH_TRIALS_PER_M = 300


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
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
    return 1 if pow(a, (p - 1) >> 1, p) == 1 else -1


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if (p & 3) == 3:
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


def curve_order_exact(a: int, b: int, p: int) -> int:
    total = p + 1
    exp = (p - 1) >> 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs != 0:
            total += 1 if pow(rhs, exp, p) == 1 else -1
    return total


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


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


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Exact unreduced double-and-add (NEVER reduces k mod r)."""
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), a, p)
    res = None
    addend = P
    while k > 0:
        if k & 1:
            res = ec_add(res, addend, a, p)
        addend = ec_add(addend, addend, a, p)
        k >>= 1
    return res


def find_generator(a: int, b: int, p: int, r: int):
    for x in range(1, p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            P = (x, y)
            if ec_mul_unreduced(r, P, a, p) is None and ec_mul_unreduced(r - 1, P, a, p) == ec_neg(P, p):
                return P
    raise RuntimeError(f"No generator found for ({a}, {b}, {p})")


def find_6_curves():
    """Find 6 certified non-anomalous prime-order curves spanning p in [1009, 3001]."""
    target_primes = [1009, 1301, 1709, 2003, 2503, 3001]
    curves = []
    for p in target_primes:
        assert is_prime(p) and 1009 <= p <= 3001
        found = None
        for a in range(1, 20):
            for b in range(1, 30):
                if (4 * a * a * a + 27 * b * b) % p == 0:
                    continue
                r = curve_order_exact(a, b, p)
                if is_prime(r) and r != p:
                    P = find_generator(a, b, p, r)
                    found = (p, a, b, r, P)
                    break
            if found is not None:
                break
        assert found is not None, f"Failed to find prime-order curve for p={p}"
        curves.append(found)
    return curves


def build_interval_fb(a: int, b: int, p: int, M: int):
    """Return first M canonical points P_i = (x_i, min(y_i, p-y_i)) with x_i >= 0."""
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue
        y = tonelli_shanks(rhs, p)
        if y is not None:
            pts.append((x, min(y, p - y)))
            if len(pts) == M:
                return pts
    raise RuntimeError(f"Curve p={p} has fewer than {M} x-coordinates")


def build_pair_map(fb_pts, a: int, p: int):
    """
    Build exact lookup map S -> list of unordered decompositions (u, s1, v, s2)
    such that s1*P_u + s2*P_v = S (with u <= v, excluding P_u - P_u = O).
    """
    M = len(fb_pts)
    neg_pts = [ec_neg(P, p) for P in fb_pts]
    pair_map = {}
    for u in range(M):
        Pu = fb_pts[u]
        nPu = neg_pts[u]
        # Doubling u == v: +2*P_u and -2*P_u
        S_pos = ec_add(Pu, Pu, a, p)
        if S_pos is not None:
            pair_map.setdefault(S_pos, []).append((u, 1, u, 1))
            pair_map.setdefault(ec_neg(S_pos, p), []).append((u, -1, u, -1))
        for v in range(u + 1, M):
            Pv = fb_pts[v]
            nPv = neg_pts[v]
            # (+1, +1) and (-1, -1)
            S1 = ec_add(Pu, Pv, a, p)
            if S1 is not None:
                pair_map.setdefault(S1, []).append((u, 1, v, 1))
                pair_map.setdefault(ec_neg(S1, p), []).append((u, -1, v, -1))
            # (+1, -1) and (-1, +1)
            S2 = ec_add(Pu, nPv, a, p)
            if S2 is not None:
                pair_map.setdefault(S2, []).append((u, 1, v, -1))
                pair_map.setdefault(ec_neg(S2, p), []).append((u, -1, v, 1))
    return pair_map


class SignedUF:
    """
    Exact signed Union-Find over M vertices mod odd prime r.
    Invariant: P_w = sign[w] * P_root + ca[w] * P + cb[w] * Q.
    Unbalanced cycles (c1 + c2 = +-2) pin P_root = ga * P + gb * Q in self.grounded.
    A balanced cycle, second unbalanced cycle in a grounded component, or bridge
    between two grounded components eliminates all factor-base vertices in O(1)
    and recovers n = log_P(Q) mod r whenever the net Q-coefficient is nonzero.
    """
    def __init__(self, M: int, r: int):
        self.r = r
        self.parent = list(range(M))
        self.sign = [1] * M
        self.ca = [0] * M
        self.cb = [0] * M
        self.grounded = {}

    def find(self, x: int):
        if self.parent[x] == x:
            return x, 1, 0, 0
        rt, sp, ap, bp = self.find(self.parent[x])
        s = self.sign[x] * sp
        a = (self.ca[x] + self.sign[x] * ap) % self.r
        b = (self.cb[x] + self.sign[x] * bp) % self.r
        self.parent[x] = rt
        self.sign[x] = s
        self.ca[x] = a
        self.cb[x] = b
        return rt, s, a, b

    def add_relation(self, u: int, s1: int, v: int, s2: int, a: int, b: int):
        r = self.r
        ru, su, au, bu = self.find(u)
        rv, sv, av, bv = self.find(v)
        A = (a - s1 * au - s2 * av) % r
        B = (b - s1 * bu - s2 * bv) % r
        c1 = s1 * su
        c2 = s2 * sv

        if ru == rv:
            c = c1 + c2  # in {-2, 0, +2}
            if c == 0:
                if B != 0:
                    return ((-A) * pow(B, -1, r)) % r
                return None
            inv_c = pow(c % r, -1, r)
            ga = (A * inv_c) % r
            gb = (B * inv_c) % r
            if ru in self.grounded:
                ga0, gb0 = self.grounded[ru]
                db = (gb - gb0) % r
                if db != 0:
                    return ((ga0 - ga) * pow(db, -1, r)) % r
                return None
            self.grounded[ru] = (ga, gb)
            return None

        if ru in self.grounded and rv in self.grounded:
            gau, gbu = self.grounded[ru]
            gav, gbv = self.grounded[rv]
            lhs_a = (c1 * gau + c2 * gav) % r
            lhs_b = (c1 * gbu + c2 * gbv) % r
            db = (lhs_b - B) % r
            if db != 0:
                return ((A - lhs_a) * pow(db, -1, r)) % r
            return None

        s_link = -c1 * c2
        a_link = (c1 * A) % r
        b_link = (c1 * B) % r
        self.parent[ru] = rv
        self.sign[ru] = s_link
        self.ca[ru] = a_link
        self.cb[ru] = b_link

        if ru in self.grounded:
            gau, gbu = self.grounded.pop(ru)
            gv_a = (s_link * (gau - a_link)) % r
            gv_b = (s_link * (gbu - b_link)) % r
            self.grounded[rv] = (gv_a, gv_b)
        return None


def run_synthetic_er_control(M: int, trials: int, rng: random.Random):
    """Matched synthetic Erdos-Renyi signed-graph control on M vertices."""
    r_ctrl = 2003
    rels = []
    for _ in range(trials):
        n_sec = rng.randint(2, r_ctrl - 2)
        p_dlog = [rng.randint(1, r_ctrl - 1) for _ in range(M)]
        uf = SignedUF(M, r_ctrl)
        cnt = 0
        while True:
            u = rng.randrange(M)
            v = rng.randrange(M)
            s1 = 1 if rng.getrandbits(1) else -1
            s2 = 1 if rng.getrandbits(1) else -1
            if u == v and s1 == -s2:
                continue
            b = rng.randint(1, r_ctrl - 1)
            a = (s1 * p_dlog[u] + s2 * p_dlog[v] - b * n_sec) % r_ctrl
            cnt += 1
            rec = uf.add_relation(u, s1, v, s2, a, b)
            if rec is not None:
                assert rec == n_sec
                rels.append(cnt)
                break
    return rels


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    curves = find_6_curves()
    violations = 0

    # Synthetic ER signed-graph controls for each M
    er_med_ratio = {}
    er_mean_ratio = {}
    for M in M_VALUES:
        er_rels = run_synthetic_er_control(M, SYNTH_TRIALS_PER_M, rng)
        er_med_ratio[M] = statistics.median(er_rels) / M
        er_mean_ratio[M] = statistics.mean(er_rels) / M
        print(
            f"Synthetic ER control M={M:3d} ({SYNTH_TRIALS_PER_M} trials): "
            f"med={statistics.median(er_rels):.1f} (med/M={er_med_ratio[M]:.4f}), "
            f"mean/M={er_mean_ratio[M]:.4f}",
            file=sys.stderr,
        )

    ec_rels_by_M = {M: [] for M in M_VALUES}
    ec_samples_by_M = {M: [] for M in M_VALUES}
    ec_verified = 0
    ec_relations_checked = 0

    for ci, (p, a, b, r, P) in enumerate(curves):
        if not (1009 <= p <= 3001 and is_prime(p) and is_prime(r) and r != p):
            violations += 1
        if ec_mul_unreduced(r, P, a, p) is not None or ec_mul_unreduced(r - 1, P, a, p) != ec_neg(P, p):
            violations += 1

        # Precompute scalar table [k]P for O(1) random sampling of R_j = [a_j]P + [b_j]Q
        # (equivalently [a_j + b_j*n mod r]P is NOT used for solving; we compute a_j*P + b_j*Q explicitly!)
        # Actually compute [k]P table once per curve so ec_add(P_table[a_j], Q_table[b_j]) is exact & fast.
        P_pow = [None] * r
        cur = None
        for k in range(r):
            P_pow[k] = cur
            cur = ec_add(cur, P, a, p)
        if cur is not None:
            violations += 1

        for M in M_VALUES:
            fb_pts = build_interval_fb(a, b, p, M)
            pair_map = build_pair_map(fb_pts, a, p)
            neg_fb = [ec_neg(pt, p) for pt in fb_pts]

            cell_rels = []
            cell_samps = []

            for _ in range(TRIALS_PER_CELL):
                n_sec = rng.randint(2, r - 2)
                Q = ec_mul_unreduced(n_sec, P, a, p)
                # Build Q multiples table (independent of knowing n_sec!)
                Q_pow = [None] * r
                cur_q = None
                for k in range(r):
                    Q_pow[k] = cur_q
                    cur_q = ec_add(cur_q, Q, a, p)

                uf = SignedUF(M, r)
                n_rel = 0
                n_samp = 0
                n_rec = None

                while n_rec is None:
                    a_j = rng.randrange(r)
                    b_j = rng.randrange(r)
                    R_j = ec_add(P_pow[a_j], Q_pow[b_j], a, p)
                    n_samp += 1
                    if R_j is None:
                        continue
                    decomps = pair_map.get(R_j)
                    if decomps is None:
                        continue
                    # Unbiased selection among all 2-sum decompositions of R_j
                    u, s1, v, s2 = decomps[rng.randrange(len(decomps))]
                    # Verify exact EC relation s1*P_u + s2*P_v == R_j
                    pt_u = fb_pts[u] if s1 == 1 else neg_fb[u]
                    pt_v = fb_pts[v] if s2 == 1 else neg_fb[v]
                    if ec_add(pt_u, pt_v, a, p) != R_j:
                        violations += 1
                    ec_relations_checked += 1
                    n_rel += 1
                    n_rec = uf.add_relation(u, s1, v, s2, a_j, b_j)

                if n_rec == n_sec and ec_mul_unreduced(n_rec, P, a, p) == Q:
                    ec_verified += 1
                else:
                    violations += 1

                cell_rels.append(n_rel)
                cell_samps.append(n_samp)
                ec_rels_by_M[M].append(n_rel)
                ec_samples_by_M[M].append(n_samp)

            print(
                f"Curve {ci+1} (p={p}, r={r}) M={M:3d} cov={len(pair_map)/(r-1):.3f} | "
                f"med_rel/M={statistics.median(cell_rels)/M:.4f} (ER {er_med_ratio[M]:.4f}) "
                f"med_samp={statistics.median(cell_samps):.1f}",
                file=sys.stderr,
            )

    # Pooled summaries per M and overall
    all_ec_ratios = []
    all_er_ratios_matched = []
    rel_diffs_pct = {}
    summary_by_M = {}

    for M in M_VALUES:
        med_r = statistics.median(ec_rels_by_M[M])
        mean_r = statistics.mean(ec_rels_by_M[M])
        med_s = statistics.median(ec_samples_by_M[M])
        mean_s = statistics.mean(ec_samples_by_M[M])
        med_ratio = med_r / M
        mean_ratio = mean_r / M
        rel_diff_pct = 100.0 * abs(med_ratio - er_med_ratio[M]) / er_med_ratio[M]
        rel_diffs_pct[M] = rel_diff_pct
        summary_by_M[M] = (med_ratio, mean_ratio, med_s, mean_s, rel_diff_pct)
        all_ec_ratios.extend([x / M for x in ec_rels_by_M[M]])
        all_er_ratios_matched.append(er_med_ratio[M])

    pooled_ec_med_ratio = statistics.median(all_ec_ratios)
    pooled_ec_mean_ratio = statistics.mean(all_ec_ratios)
    pooled_er_med_ratio = statistics.mean(all_er_ratios_matched)
    pooled_rel_diff_pct = 100.0 * abs(pooled_ec_med_ratio - pooled_er_med_ratio) / pooled_er_med_ratio
    all_within_15pct = all(d <= 15.0 for d in rel_diffs_pct.values())

    elapsed = time.perf_counter() - t0
    print(
        f"Elapsed: {elapsed:.3f}s | verified={ec_verified}/{len(curves)*len(M_VALUES)*TRIALS_PER_CELL} "
        f"rel_checked={ec_relations_checked} violations={violations}\n"
        f"M= 40: EC med/M={summary_by_M[40][0]:.4f} vs ER={er_med_ratio[40]:.4f} (diff {rel_diffs_pct[40]:.2f}%), med_samp={summary_by_M[40][2]:.1f}\n"
        f"M= 80: EC med/M={summary_by_M[80][0]:.4f} vs ER={er_med_ratio[80]:.4f} (diff {rel_diffs_pct[80]:.2f}%), med_samp={summary_by_M[80][2]:.1f}\n"
        f"M=120: EC med/M={summary_by_M[120][0]:.4f} vs ER={er_med_ratio[120]:.4f} (diff {rel_diffs_pct[120]:.2f}%), med_samp={summary_by_M[120][2]:.1f}\n"
        f"Pooled: EC med/M={pooled_ec_med_ratio:.4f} (mean {pooled_ec_mean_ratio:.4f}) vs ER={pooled_er_med_ratio:.4f} (diff {pooled_rel_diff_pct:.2f}%)",
        file=sys.stderr,
    )

    result = {
        "task": "T-9515",
        "seed": SEED,
        "curves_count": len(curves),
        "trials_per_cell": TRIALS_PER_CELL,
        "total_ec_trials": len(curves) * len(M_VALUES) * TRIALS_PER_CELL,
        "ec_verified_count": ec_verified,
        "ec_relations_checked": ec_relations_checked,
        "M40_ec_med_ratio": round(summary_by_M[40][0], 6),
        "M40_ec_mean_ratio": round(summary_by_M[40][1], 6),
        "M40_ec_med_samples": round(summary_by_M[40][2], 2),
        "M40_er_med_ratio": round(er_med_ratio[40], 6),
        "M40_rel_diff_pct": round(rel_diffs_pct[40], 4),
        "M80_ec_med_ratio": round(summary_by_M[80][0], 6),
        "M80_ec_mean_ratio": round(summary_by_M[80][1], 6),
        "M80_ec_med_samples": round(summary_by_M[80][2], 2),
        "M80_er_med_ratio": round(er_med_ratio[80], 6),
        "M80_rel_diff_pct": round(rel_diffs_pct[80], 4),
        "M120_ec_med_ratio": round(summary_by_M[120][0], 6),
        "M120_ec_mean_ratio": round(summary_by_M[120][1], 6),
        "M120_ec_med_samples": round(summary_by_M[120][2], 2),
        "M120_er_med_ratio": round(er_med_ratio[120], 6),
        "M120_rel_diff_pct": round(rel_diffs_pct[120], 4),
        "pooled_ec_med_ratio": round(pooled_ec_med_ratio, 6),
        "pooled_ec_mean_ratio": round(pooled_ec_mean_ratio, 6),
        "pooled_er_med_ratio": round(pooled_er_med_ratio, 6),
        "pooled_rel_diff_pct": round(pooled_rel_diff_pct, 4),
        "all_M_within_15pct": all_within_15pct,
        "violations": violations,
    }
    print(
        f"T-9515 rel-graph: M40={summary_by_M[40][0]:.4f}/{er_med_ratio[40]:.4f}, "
        f"M80={summary_by_M[80][0]:.4f}/{er_med_ratio[80]:.4f}, "
        f"M120={summary_by_M[120][0]:.4f}/{er_med_ratio[120]:.4f}, "
        f"verified={ec_verified}/270, violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
