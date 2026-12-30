#!/usr/bin/env python3
"""
T-10264: Independent experiment on negation-map Pollard rho with doubling
escape on prime-order elliptic curves with p in (2^16, 2^20].

Protocol (fresh implementation, pure standard library):
  * Four fresh prime-order short-Weierstrass curves E/F_p, p > 2^16,
    with #E(F_p) = r prime (certified by exact Legendre point count).
  * A base point P of order r and N independent target instances Q=[d]P,
    d uniform in {1,...,r-1}, are sampled per curve.
  * Arm S (standard): r-adding walk on full points X=(x,y):
        X_{k+1} = X_k + D_j,  j = h_full(x,y) mod L,
        (a,b) -> (a+u_j, b+v_j) mod r,  X = [a]P + [b]Q.
  * Arm N (negation-map): same increments D_j = [u_j]P + [v_j]Q, but the
    state is the canonical class +-X represented by the unique point with
    y <= (p-1)/2 (x-axis quotient by the negation map).  The walk on the
    quotient is
        [X] -> [canon(X) + D_j],  j = h_class(x) mod L.
    Coefficients are negated whenever the canonical representative changes
    sign, preserving X = [a]P + [b]Q.
  * Both arms use L=32 branches with random (u_j,v_j) mod r regenerated per
    paired instance, identical for both arms of the pair.  Collision is the
    first repeat of a stored state key (full point for S, canonical point
    for N); the recovered d is checked by [d]P == Q.
  * Fruitless collisions (degenerate relation, typically the 2-cycle
    produced by two consecutive identical branches after canonicalization)
    trigger the doubling escape X <- [2]X (coefficients doubled), with the
    seen-state table retained.  Each escape doubling is counted separately.
  * Reported collision steps: total group-addition steps = walk transitions
    + escape doublings.  Ratio = mean(total steps | standard) /
    mean(total steps | negation-map).  Paired bootstrap 95% CIs resample
    trial pairs within each curve (stratified across curves for the pooled
    estimate).
"""
import json
import math
import random
import statistics
import sys
import time

MASK = (1 << 64) - 1
SQRT2 = math.sqrt(2.0)
L_BRANCHES = 32
N_TRIALS = 300
BOOT = 4000

# Fresh curves generated for this task (seed 20261230), p in (2^16, 2^20],
# #E(F_p)=r prime, P of order r.
CURVES = [
    {"p": 70003,  "a": 64948,  "b": 67902,  "P": (13497, 41585),   "r": 69779},
    {"p": 150011, "a": 93488,  "b": 82151,  "P": (92549, 52907),   "r": 150061},
    {"p": 330019, "a": 155342, "b": 78812,  "P": (222507, 4314),   "r": 329489},
    {"p": 650011, "a": 225622, "b": 447274, "P": (540025, 311535), "r": 650269},
]


def splitmix64(x):
    x = (x + 0x9E3779B97F4A7C15) & MASK
    z = x
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
    return (z ^ (z >> 31)) & MASK


def is_prime_small(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


class Curve:
    def __init__(self, p, a, b, P, r):
        self.p = p
        self.a = a
        self.b = b
        self.P = tuple(P)
        self.r = r

    def on_curve(self, X):
        if X is None:
            return True
        x, y = X
        p = self.p
        return (y * y - (x * x * x + self.a * x + self.b)) % p == 0

    def neg(self, X):
        if X is None:
            return None
        return (X[0], (-X[1]) % self.p)

    def add(self, X, Y):
        if X is None:
            return Y
        if Y is None:
            return X
        p = self.p
        x1, y1 = X
        x2, y2 = Y
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1 + self.a) * pow((2 * y1) % p, -1, p) % p
        else:
            lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def dbl(self, X):
        if X is None:
            return None
        p = self.p
        x, y = X
        if y == 0:
            return None
        lam = (3 * x * x + self.a) * pow((2 * y) % p, -1, p) % p
        x3 = (lam * lam - 2 * x) % p
        y3 = (lam * (x - x3) - y) % p
        return (x3, y3)

    def mul(self, k, X):
        if k < 0:
            return self.mul(-k, self.neg(X))
        R = None
        Y = X
        while k:
            if k & 1:
                R = self.add(R, Y)
            k >>= 1
            if k:
                Y = self.dbl(Y)
        return R


def count_points(C):
    """Exact #E(F_p) = p + 1 + sum_x Legendre(x^3+a*x+b)."""
    p = C.p
    sq = bytearray(p)
    for y in range(1, (p + 1) // 2):
        sq[(y * y) % p] = 1
    s = 0
    a = C.a
    b = C.b
    for x in range(p):
        v = (x * x * x + a * x + b) % p
        if v:
            s += 1 if sq[v] else -1
    return p + 1 + s


def solve_from(C, Q, r, a, b, a0, b0):
    da = (a - a0) % r
    db = (b - b0) % r
    if db == 0:
        return None
    dg = (-da * pow(db, -1, r)) % r
    if C.mul(dg, C.P) == Q:
        return dg
    return None


def solve_zero(C, Q, r, a, b):
    if b % r == 0:
        return None
    dg = (-a * pow(b % r, -1, r)) % r
    if C.mul(dg, C.P) == Q:
        return dg
    return None


def gen_instance_increments(C, Q, rng, L=L_BRANCHES):
    """Random r-adding increments (u_j,v_j) mod r with non-degenerate D_j."""
    while True:
        inc = [(rng.randrange(1, C.r), rng.randrange(1, C.r)) for _ in range(L)]
        if len(set(inc)) < L:
            continue
        Ds = [C.add(C.mul(u, C.P), C.mul(v, Q)) for (u, v) in inc]
        if any(D is None for D in Ds):
            continue
        if len(set(Ds)) < L:
            continue
        return inc, Ds


def run_standard(C, Q, inc, Ds, seed):
    p = C.p
    r = C.r
    L = len(inc)
    X = Q
    a, b = 0, 1
    seen = {X: (a, b)}
    walk_steps = 0
    escapes = 0
    collisions = 0
    zero_events = 0
    max_steps = 200000
    while walk_steps + escapes < max_steps:
        x, y = X
        j = splitmix64((((x << 21) ^ y) ^ seed) & MASK) & (L - 1)
        u, v = inc[j]
        X = C.add(X, Ds[j])
        a = (a + u) % r
        b = (b + v) % r
        walk_steps += 1
        while True:
            if X is None:
                collisions += 1
                zero_events += 1
                dg = solve_zero(C, Q, r, a, b)
                if dg is not None:
                    return walk_steps, escapes, collisions, zero_events, dg
                X = Ds[0]
                a, b = inc[0][0] % r, inc[0][1] % r
                escapes += 1
                continue
            if X in seen:
                collisions += 1
                a0, b0 = seen[X]
                dg = solve_from(C, Q, r, a, b, a0, b0)
                if dg is not None:
                    return walk_steps, escapes, collisions, zero_events, dg
                X = C.dbl(X)
                a = (2 * a) % r
                b = (2 * b) % r
                escapes += 1
                continue
            seen[X] = (a, b)
            break
    raise RuntimeError("standard walk exceeded step cap")


def run_negation(C, Q, inc, Ds, seed):
    p = C.p
    r = C.r
    L = len(inc)
    X = Q
    a, b = 0, 1
    if 2 * X[1] > p:
        X = C.neg(X)
        a, b = 0, (-1) % r

    def canon(Y, aa, bb):
        if 2 * Y[1] > p:
            return C.neg(Y), (-aa) % r, (-bb) % r
        return Y, aa, bb

    seen = {X: (a, b)}
    walk_steps = 0
    escapes = 0
    collisions = 0
    zero_events = 0
    max_steps = 200000
    while walk_steps + escapes < max_steps:
        x, y = X
        j = splitmix64(((x << 21) ^ seed) & MASK) & (L - 1)
        u, v = inc[j]
        Y = C.add(X, Ds[j])
        aa = (a + u) % r
        bb = (b + v) % r
        if Y is not None:
            Y, aa, bb = canon(Y, aa, bb)
        X, a, b = Y, aa, bb
        walk_steps += 1
        while True:
            if X is None:
                collisions += 1
                zero_events += 1
                dg = solve_zero(C, Q, r, a, b)
                if dg is not None:
                    return walk_steps, escapes, collisions, zero_events, dg
                X = Ds[0]
                a, b = inc[0][0] % r, inc[0][1] % r
                if 2 * X[1] > p:
                    X = C.neg(X)
                    a, b = (-a) % r, (-b) % r
                escapes += 1
                continue
            if X in seen:
                collisions += 1
                a0, b0 = seen[X]
                dg = solve_from(C, Q, r, a, b, a0, b0)
                if dg is not None:
                    return walk_steps, escapes, collisions, zero_events, dg
                X = C.dbl(X)
                a = (2 * a) % r
                b = (2 * b) % r
                if X is not None:
                    X, a, b = canon(X, a, b)
                escapes += 1
                continue
            seen[X] = (a, b)
            break
    raise RuntimeError("negation walk exceeded step cap")


def percentile(sorted_vals, q):
    if not sorted_vals:
        return float("nan")
    pos = q * (len(sorted_vals) - 1)
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    if lo == hi:
        return sorted_vals[lo]
    frac = pos - lo
    return sorted_vals[lo] * (1 - frac) + sorted_vals[hi] * frac


def bootstrap_ratio_ci(pairs_by_curve, rng, B=BOOT):
    """Stratified paired bootstrap CI for ratio of mean total steps."""
    boots = []
    for _ in range(B):
        sum_s = 0.0
        sum_n = 0.0
        cnt = 0
        for pairs in pairs_by_curve:
            k = len(pairs)
            for _ in range(k):
                s, n = pairs[rng.randrange(k)]
                sum_s += s
                sum_n += n
                cnt += 1
        boots.append(sum_s / sum_n)
    boots.sort()
    return percentile(boots, 0.025), percentile(boots, 0.975), boots


def main():
    t_start = time.time()
    rng_master = random.Random(10264)
    assert len(CURVES) >= 3
    curves_cert = []
    all_pairs_by_curve = []
    all_walk_pairs_by_curve = []
    per_curve_stats = []
    total_trials = 0
    total_verified = 0
    total_escapes_s = 0
    total_escapes_n = 0
    total_steps_s = 0
    total_steps_n = 0
    total_walk_s = 0
    total_walk_n = 0
    total_collisions_s = 0
    total_collisions_n = 0
    total_zero = 0

    for ci, cfg in enumerate(CURVES):
        C = Curve(cfg["p"], cfg["a"], cfg["b"], cfg["P"], cfg["r"])
        p, r = C.p, C.r
        assert p > 3 and p > (1 << 16) and p <= (1 << 20)
        assert is_prime_small(p) and is_prime_small(r)
        assert (4 * pow(C.a, 3, p) + 27 * pow(C.b, 2, p)) % p != 0
        assert C.a % p != 0 and C.b % p != 0  # j not in {0,1728}
        assert C.on_curve(C.P)
        assert C.mul(r, C.P) is None  # P has prime order r
        E_order = count_points(C)
        assert E_order == r, (E_order, r)
        curves_cert.append({
            "p": p, "a": C.a, "b": C.b, "r": r, "P": list(C.P),
            "field_order_bits": p.bit_length(), "point_count_certified": E_order,
        })

        rng = random.Random(20261230 + 1000 * ci)
        pairs = []
        std_steps = []
        neg_steps = []
        std_walks = []
        neg_walks = []
        es_list = []
        en_list = []
        for t in range(N_TRIALS):
            d = rng.randrange(1, r)
            Q = C.mul(d, C.P)
            inc, Ds = gen_instance_increments(C, Q, rng, L_BRANCHES)
            ws, es, cs, zs, ds = run_standard(C, Q, inc, Ds, seed=(ci * 1000003 + t * 2 + 1))
            wn, en, cn, zn, dn = run_negation(C, Q, inc, Ds, seed=(ci * 1000003 + t * 2 + 2))
            if ds != d or dn != d:
                raise AssertionError("recovered discrete log mismatch")
            # independent final verification of both recovered values
            if C.mul(ds, C.P) != Q or C.mul(dn, C.P) != Q:
                raise AssertionError("independent [d]P == Q verification failed")
            st_s = ws + es
            st_n = wn + en
            std_steps.append(st_s)
            neg_steps.append(st_n)
            std_walks.append(ws)
            neg_walks.append(wn)
            pairs.append((st_s, st_n))
            es_list.append(es)
            en_list.append(en)
            total_trials += 1
            total_verified += 1
            total_escapes_s += es
            total_escapes_n += en
            total_steps_s += st_s
            total_steps_n += st_n
            total_walk_s += ws
            total_walk_n += wn
            total_collisions_s += cs
            total_collisions_n += cn
            total_zero += zs + zn
        all_pairs_by_curve.append(pairs)
        all_walk_pairs_by_curve.append(list(zip(std_walks, neg_walks)))

        mean_s = statistics.mean(std_steps)
        mean_n = statistics.mean(neg_steps)
        ratio_means = mean_s / mean_n
        boot_rng = random.Random(9000 + ci)
        lo, hi, boots = bootstrap_ratio_ci([pairs], boot_rng, B=BOOT)
        walk_ratio = sum(std_walks) / sum(neg_walks)
        paired_ratios = [s / n for s, n in pairs]
        log_ratios = [math.log(s / n) for s, n in pairs]
        gmean = math.exp(statistics.mean(log_ratios))
        gse = statistics.stdev(log_ratios) / math.sqrt(len(log_ratios))
        g_lo = math.exp(statistics.mean(log_ratios) - 1.96 * gse)
        g_hi = math.exp(statistics.mean(log_ratios) + 1.96 * gse)
        esc_s_curve = sum(es_list)
        esc_n_curve = sum(en_list)
        per_curve_stats.append({
            "curve_index": ci,
            "p": p,
            "r": r,
            "trials": N_TRIALS,
            "mean_std_steps": mean_s,
            "mean_neg_steps": mean_n,
            "mean_std_walk_steps": statistics.mean(std_walks),
            "mean_neg_walk_steps": statistics.mean(neg_walks),
            "ratio_of_means": ratio_means,
            "ratio_ci95": [lo, hi],
            "ci_contains_sqrt2": bool(lo <= SQRT2 <= hi),
            "ci_contains_1": bool(lo <= 1.0 <= hi),
            "walk_only_ratio": walk_ratio,
            "escape_steps_std": esc_s_curve,
            "escape_steps_neg": esc_n_curve,
            "escape_rate_neg": esc_n_curve / sum(neg_steps),
            "mean_paired_ratio": statistics.mean(paired_ratios),
            "median_paired_ratio": statistics.median(paired_ratios),
            "geometric_mean_paired_ratio": gmean,
            "geometric_mean_ci95_normal": [g_lo, g_hi],
        })
        print(f"curve {ci}: p={p} r={r} mean_std={mean_s:.2f} mean_neg={mean_n:.2f} "
              f"ratio={ratio_means:.4f} CI95=[{lo:.4f},{hi:.4f}] time={time.time()-t_start:.1f}s",
              file=sys.stderr)

    pooled_lo, pooled_hi, pooled_boots = bootstrap_ratio_ci(
        all_pairs_by_curve, random.Random(424242), B=BOOT)
    pooled_ratio = total_steps_s / total_steps_n
    pooled_walk_ratio = total_walk_s / total_walk_n
    walk_lo, walk_hi, _ = bootstrap_ratio_ci(all_walk_pairs_by_curve, random.Random(737373), B=BOOT)
    # two-sided bootstrap p-values computed from pooled bootstrap distribution
    def boot_pvalue(boots, target):
        le = sum(1 for b in boots if b <= target) / len(boots)
        ge = sum(1 for b in boots if b >= target) / len(boots)
        return 2.0 * min(le, ge)
    p_vs_1 = boot_pvalue(pooled_boots, 1.0)
    p_vs_sqrt2 = boot_pvalue(pooled_boots, SQRT2)
    result = {
        "ok": True,
        "task": "T-10264",
        "method": "paired standard vs negation-map r-adding Pollard rho with doubling escape",
        "L_branches": L_BRANCHES,
        "trials_per_curve": N_TRIALS,
        "curves": curves_cert,
        "per_curve": per_curve_stats,
        "pooled": {
            "trials": total_trials,
            "verified_discrete_logs": total_verified,
            "verification_rate": total_verified / total_trials,
            "mean_std_steps": total_steps_s / total_trials,
            "mean_neg_steps": total_steps_n / total_trials,
            "ratio_of_means": pooled_ratio,
            "ratio_of_means_ci95": [pooled_lo, pooled_hi],
            "ratio_ci95_contains_sqrt2": bool(pooled_lo <= SQRT2 <= pooled_hi),
            "ratio_ci95_contains_1": bool(pooled_lo <= 1.0 <= pooled_hi),
            "bootstrap_p_two_sided_vs_1": p_vs_1,
            "bootstrap_p_two_sided_vs_sqrt2": p_vs_sqrt2,
            "walk_only_ratio": pooled_walk_ratio,
            "walk_only_ratio_ci95": [walk_lo, walk_hi],
            "walk_only_ci95_contains_sqrt2": bool(walk_lo <= SQRT2 <= walk_hi),
            "escape_steps_std": total_escapes_s,
            "escape_steps_neg": total_escapes_n,
            "escape_rate_std": total_escapes_s / total_steps_s,
            "escape_rate_neg": total_escapes_n / total_steps_n,
            "zero_point_events": total_zero,
            "collisions_std": total_collisions_s,
            "collisions_neg": total_collisions_n,
        },
        "elapsed_sec": round(time.time() - t_start, 2),
    }
    print(json.dumps(result, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps({
        "ok": True,
        "trials": total_trials,
        "verified": total_verified,
        "curves": len(CURVES),
        "ratio_of_means": round(pooled_ratio, 6),
        "ratio_ci95_contains_sqrt2": bool(pooled_lo <= SQRT2 <= pooled_hi),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
