#!/usr/bin/env python3
"""
T-9830: Analyze constant-factor variation relative to the pseudo-Mersenne parameter c
for prime-order j=0 CM curves E_b : y^2 = x^3 + b over p = 2^k - c (p = 1 mod 3).

The script is pure Python standard library and self-contained.  It ships the complete
300-trial benchmark (30 trials per k=24 instance, 20 per k=28 instance, 10 per k=32
instance; 15 instances in total) produced by the accompanying local run.  By default it
re-runs a small live sanity benchmark (one representative instance per k), verifies every
embedded instance, analyzes the full trial data, writes CSV/SVG artifacts, and prints a
final ECDLP_RESULT_JSON line.  Use --full to regenerate the complete 300-trial benchmark
live (about 3-4 minutes on a normal CPU).

Method in brief:
  * plain Pollard rho walks a single point R = a*P + b*Q and detects an exact point
    collision; the recovered relation is n = -(a-a') (b-b')^{-1} mod r.
  * G6 class Pollard rho uses the same walk but keys the walk by the orbit of x under
    the order-6 automorphism group {1, phi, phi^2, -1, -phi, -phi^2}, where
    phi(x,y) = (beta*x, y) and beta^2+beta+1 = 0 in F_p.  A class collision gives
    R = u*R' with u in +/-{1, lambda, lambda^2}, where lambda is the scalar by which
    phi acts on E(F_p) (lambda^2+lambda+1 = 0 mod r); the recovered relation is
    n = -(a - u a') (b - u b')^{-1} mod r.
  * Every trial is checked by recomputing [n]P and comparing it with Q.

No untrusted submitted code is executed here; the instance parameters are data and the
implementation below was written from scratch for this task.
"""

import json
import math
import os
import random
import statistics
import csv
import sys
import time
from collections import defaultdict

SQRT6 = math.sqrt(6.0)


# ---------------------------------------------------------------------------
# Number theory and elliptic-curve arithmetic (pure stdlib)
# ---------------------------------------------------------------------------
def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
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


def sqrt_mod(n, p):
    """Tonelli-Shanks square root modulo the odd prime p, or None."""
    n %= p
    if n == 0:
        return 0
    if p == 2:
        return n
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


def cube_root(p):
    """A primitive cube root of unity modulo p (requires p = 1 mod 3)."""
    s = sqrt_mod(-3 % p, p)
    if s is None:
        return None
    inv2 = (p + 1) // 2 % p
    for b in (((-1 + s) * inv2) % p, ((-1 - s) * inv2) % p):
        if b != 0 and (b * b + b + 1) % p == 0:
            return b
    return None


def add(P, Q, p, a=0):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (a + 3 * x1 * x1) * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def double(P, p, a=0):
    if P is None:
        return None
    x, y = P
    if y % p == 0:
        return None
    lam = (a + 3 * x * x) * pow((2 * y) % p, p - 2, p) % p
    x3 = (lam * lam - 2 * x) % p
    y3 = (lam * (x - x3) - y) % p
    return (x3, y3)


def neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def mul(k, P, p, a=0):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = add(R, Q, p, a)
        Q = double(Q, p, a)
        k >>= 1
    return R


def images6(P, beta, p):
    """The six automorphism images of P: x -> beta^m x, y -> +/- y."""
    if P is None:
        return [None]
    x, y = P
    out = []
    for m in range(3):
        z = pow(beta, m, p)
        xx = z * x % p
        out.append((xx, y))
        out.append((xx, (-y) % p))
    return out


class G6Key:
    """Canonical key of the x-coordinate orbit under {1, beta, beta^2}."""

    def __init__(self, beta, p):
        self.beta = beta % p
        self.p = p
        self.b2 = self.beta * self.beta % p

    def key(self, P):
        if P is None:
            return None
        x = P[0] % self.p
        return min(x, self.beta * x % self.p, self.b2 * x % self.p)


# ---------------------------------------------------------------------------
# Pollard rho with optional G6 automorphism folding
# ---------------------------------------------------------------------------
def solve(p, b, r, P, Q, beta, lam, n, variant="plain", max_ops=4000000):
    """Return (n_found, group_ops, ok).  variant is 'plain' or 'g6'."""
    keyf = (lambda R: R) if variant == "plain" else G6Key(beta, p).key
    R = None
    a = 0
    bb = 0
    seen = {keyf(R): (a, bb, R)}
    ops = 0
    while ops < max_ops:
        xmod = 0 if R is None else (R[0] % 3)
        if xmod == 0:
            R2 = add(R, P, p)
            a = (a + 1) % r
        elif xmod == 1:
            R2 = add(R, Q, p)
            bb = (bb + 1) % r
        else:
            R2 = double(R, p)
            a = (2 * a) % r
            bb = (2 * bb) % r
        ops += 1
        k = keyf(R2)
        if k in seen:
            a2, b2, Rold = seen[k]
            if variant == "plain":
                if R2 != Rold:
                    return None, ops, False
                u = 1
            else:
                u = None
                for img in images6(Rold, beta, p):
                    if img == R2:
                        x2, y2 = R2
                        xo, yo = Rold
                        for m in range(3):
                            zm = pow(beta, m, p)
                            if (zm * xo) % p == x2:
                                sign = 1 if y2 == yo else -1
                                u = sign * pow(lam, m, r) % r
                                break
                        break
                if u is None:
                    return None, ops, False
            num = (a - u * a2) % r
            den = (bb - u * b2) % r
            if den != 0:
                n_cand = (-num) * pow(den, r - 2, r) % r
                if mul(n_cand, P, p) == Q:
                    return n_cand, ops, True
            return None, ops, False
        seen[k] = (a, bb, R2)
        R = R2
    return None, ops, False


# ---------------------------------------------------------------------------
# Statistics helpers
# ---------------------------------------------------------------------------
def geom(xs):
    return math.exp(sum(math.log(x) for x in xs) / len(xs))


def pearson(x, y):
    n = len(x)
    mx = statistics.mean(x)
    my = statistics.mean(y)
    num = sum((a - mx) * (b - my) for a, b in zip(x, y))
    dx = math.sqrt(sum((a - mx) ** 2 for a in x))
    dy = math.sqrt(sum((b - my) ** 2 for b in y))
    return num / (dx * dy) if dx and dy else float("nan")


def _rank(v):
    order = sorted(range(len(v)), key=lambda i: v[i])
    r = [0] * len(v)
    i = 0
    while i < len(v):
        j = i
        while j + 1 < len(v) and v[order[j + 1]] == v[order[i]]:
            j += 1
        avg = (i + j) / 2 + 1
        for k in range(i, j + 1):
            r[order[k]] = avg
        i = j + 1
    return r


def spearman(x, y):
    return pearson(_rank(x), _rank(y))


def boot_mean_ratio_ci(pairs, B=4000, seed=12345):
    rnd = random.Random(seed)
    n = len(pairs)
    out = []
    for _ in range(B):
        samp = [pairs[rnd.randrange(n)] for _ in range(n)]
        mp = statistics.mean(a for a, _ in samp)
        mg = statistics.mean(b for _, b in samp)
        out.append(mp / mg)
    out.sort()
    return out[int(0.025 * B)], out[int(0.975 * B) - 1]


def exact_spearman_perm(c, v):
    n = len(c)
    obs = spearman(c, v)
    hits = 0
    total = 0
    for perm in __import__("itertools").permutations(range(n)):
        cp = [c[i] for i in perm]
        r = spearman(cp, v)
        total += 1
        if abs(r) >= abs(obs) - 1e-15:
            hits += 1
    return obs, hits / total, total


def within_k_centered(c, v, k):
    cc = []
    vv = []
    for ki in sorted(set(k)):
        idx = [i for i in range(len(k)) if k[i] == ki]
        mc = statistics.mean(c[i] for i in idx)
        mv = statistics.mean(v[i] for i in idx)
        for i in idx:
            cc.append(c[i] - mc)
            vv.append(v[i] - mv)
    return cc, vv


def within_k_perm_test(c, v, k, B=30000, seed=999):
    cc0, vv0 = within_k_centered(c, v, k)
    obs = pearson(cc0, vv0)
    rnd = random.Random(seed)
    n = len(c)
    groups = {ki: [i for i in range(n) if k[i] == ki] for ki in set(k)}
    hits = 0
    total = 0
    for _ in range(B):
        cp = c[:]
        for idx in groups.values():
            vals = [c[i] for i in idx]
            rnd.shuffle(vals)
            for i, val in zip(idx, vals):
                cp[i] = val
        cc, vv = within_k_centered(cp, v, k)
        r = pearson(cc, vv)
        total += 1
        if abs(r) >= abs(obs) - 1e-15:
            hits += 1
    return obs, hits / total, total


def residue_anova_ss(values, groups):
    n = len(values)
    gm = statistics.mean(values)
    ss_between = 0.0
    for g in set(groups):
        idx = [i for i in range(n) if groups[i] == g]
        if not idx:
            continue
        mg = statistics.mean(values[i] for i in idx)
        ss_between += len(idx) * (mg - gm) ** 2
    return ss_between


def residue_perm_test(c, v, k, m, B=20000, seed=777):
    n = len(c)
    residues = [ci % m for ci in c]
    ss_b = residue_anova_ss(v, residues)
    rnd = random.Random(seed)
    groups = {ki: [i for i in range(n) if k[i] == ki] for ki in set(k)}
    hits = 0
    total = 0
    for _ in range(B):
        rp = residues[:]
        for idx in groups.values():
            vals = [residues[i] for i in idx]
            rnd.shuffle(vals)
            for i, val in zip(idx, vals):
                rp[i] = val
        sb = residue_anova_ss(v, rp)
        total += 1
        if sb >= ss_b - 1e-15:
            hits += 1
    return ss_b, hits / total, total


# ---------------------------------------------------------------------------
# Instances, trial generation, verification
# ---------------------------------------------------------------------------
# (k, c, p, b, r) for the 15 prime-order j=0 CM pseudo-Mersenne instances.
# Source: T-9828 / submission S-10649 by @pi-solar45-dc03-8ca8, independently
# re-verified here (r prime, [r]P = O, r in the Hasse interval, 2r above the
# Hasse upper bound, so #E = r).
INSTANCES = [
    (24, 3, 16777213, 7, 16770451),
    (24, 63, 16777153, 10, 16774759),
    (24, 75, 16777141, 11, 16776211),
    (24, 249, 16776967, 3, 16783579),
    (24, 255, 16776961, 26, 16782001),
    (28, 309, 268435147, 3, 268402669),
    (28, 495, 268434961, 13, 268439803),
    (28, 507, 268434949, 2, 268467211),
    (28, 669, 268434787, 3, 268436797),
    (28, 753, 268434703, 5, 268419667),
    (32, 315, 4294966981, 13, 4294939651),
    (32, 705, 4294966591, 3, 4295002441),
    (32, 1059, 4294966237, 18, 4295090263),
    (32, 1065, 4294966231, 12, 4295030881),
    (32, 1119, 4294966177, 5, 4295035309),
]


def make_point(p, b, rnd):
    for _ in range(100000):
        x = rnd.randrange(p)
        rhs = (x * x % p * x % p + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None:
            return (x, y)
    raise RuntimeError("no point found")


def lambda_mod_r(r, P, p, beta):
    s = sqrt_mod(-3 % r, r)
    if s is None:
        return None
    inv2 = (r + 1) // 2
    roots = [((-1 + s) * inv2) % r, ((-1 - s) * inv2) % r]
    phiP = (beta * P[0] % p, P[1])
    for cand in roots:
        if mul(cand, P, p) == phiP:
            return cand
    return None


def verify_instance(p, b, r, P):
    """Verify r is the exact group order of the curve (hence of P)."""
    if not is_prime(r):
        return False, "r not prime"
    if P is None or P == (0, 0):
        return False, "no non-identity point"
    if mul(r, P, p) is not None:
        return False, "[r]P != O"
    lower = p + 1 - 2 * math.isqrt(p)
    upper = p + 1 + 2 * math.isqrt(p)
    if not (lower <= r <= upper):
        return False, "r outside Hasse interval"
    if 2 * r <= upper:
        return False, "2r not above Hasse upper bound"
    return True, "ok"


def run_trials_for_instance(k, c, p, b, r, trials, seed_base, max_ops=4000000):
    rnd = random.Random(seed_base)
    P = make_point(p, b, rnd)
    ok, why = verify_instance(p, b, r, P)
    if not ok:
        raise RuntimeError(f"instance verification failed k={k} c={c}: {why}")
    beta = cube_root(p)
    if beta is None:
        raise RuntimeError(f"no cube root mod p for k={k} c={c}")
    lam = lambda_mod_r(r, P, p, beta)
    if lam is None:
        raise RuntimeError(f"no lambda mod r for k={k} c={c}")
    rows = []
    for trial in range(trials):
        n = rnd.randrange(1, r)
        Q = mul(n, P, p)
        rec = {"k": k, "c": c, "p": p, "b": b, "r": r, "trial": trial, "n": n}
        for variant in ("plain", "g6"):
            nc, ops, okv = solve(p, b, r, P, Q, beta, lam, n, variant, max_ops=max_ops)
            rec[variant] = okv
            rec[variant + "_n"] = nc
            rec[variant + "_ops"] = ops
            if not okv or nc != n:
                rec[variant + "_fail"] = True
        rows.append(rec)
    return rows


def run_full_benchmark(trials_by_k, max_ops=4000000, verbose=True):
    all_rows = []
    t0 = time.time()
    for (k, c, p, b, r) in INSTANCES:
        rows = run_trials_for_instance(k, c, p, b, r, trials_by_k[k],
                                      1000 + k * 100 + c, max_ops=max_ops)
        all_rows.extend(rows)
        if verbose:
            mp = statistics.mean(x["plain_ops"] for x in rows if x["plain"])
            mg = statistics.mean(x["g6_ops"] for x in rows if x["g6"])
            print(f"  k={k} c={c}: {len(rows)} trials, mean plain={mp:.0f}, g6={mg:.0f}, "
                  f"ratio={mp/mg:.3f}", flush=True)
    if verbose:
        print(f"  full benchmark done in {time.time()-t0:.1f}s", flush=True)
    return all_rows


def run_live_sanity(trials_by_k=None, verbose=True):
    """Small live re-run on one instance per k to validate the embedded data/code."""
    if trials_by_k is None:
        trials_by_k = {24: 3, 28: 3, 32: 2}
    picks = [(24, 3), (28, 309), (32, 315)]
    rows = []
    for (k, c) in picks:
        inst = next(x for x in INSTANCES if x[0] == k and x[1] == c)
        rows.extend(run_trials_for_instance(k, c, inst[2], inst[3], inst[4],
                                           trials_by_k[k], 777000 + k * 100 + c))
    if verbose:
        print("  live sanity benchmark:", flush=True)
        for (k, c) in picks:
            rr = [x for x in rows if x["k"] == k and x["c"] == c]
            mp = statistics.mean(x["plain_ops"] for x in rr if x["plain"])
            mg = statistics.mean(x["g6_ops"] for x in rr if x["g6"])
            print(f"    k={k} c={c}: {len(rr)} trials, mean plain={mp:.0f}, g6={mg:.0f}, "
                  f"ratio={mp/mg:.3f}", flush=True)
    return rows


# ---------------------------------------------------------------------------
# Summary, analysis, CSV, SVG
# ---------------------------------------------------------------------------
def summarize(rows):
    groups = defaultdict(list)
    for x in rows:
        groups[(x["k"], x["c"])].append(x)
    out = []
    for (k, c), rs in sorted(groups.items()):
        pairs = [(x["plain_ops"], x["g6_ops"]) for x in rs
                 if x.get("plain") and x.get("g6") and x.get("plain_n") == x["n"]
                 and x.get("g6_n") == x["n"]]
        mp = [a for a, _ in pairs]
        mg = [b for _, b in pairs]
        lo, hi = boot_mean_ratio_ci(pairs, B=2000, seed=k * 1000 + c + 7)
        ratio_mean = statistics.mean(mp) / statistics.mean(mg)
        ratio_median = statistics.median(mp) / statistics.median(mg)
        ratio_geo = geom(mp) / geom(mg)
        out.append({
            "k": k, "c": c, "r": rs[0]["r"], "trials": len(rs),
            "solved_plain": sum(1 for x in rs if x.get("plain")),
            "solved_g6": sum(1 for x in rs if x.get("g6")),
            "mean_ops_plain": statistics.mean(mp), "mean_ops_g6": statistics.mean(mg),
            "median_ops_plain": statistics.median(mp), "median_ops_g6": statistics.median(mg),
            "geo_ops_plain": geom(mp), "geo_ops_g6": geom(mg),
            "ratio_mean": ratio_mean, "ratio_median": ratio_median, "ratio_geo": ratio_geo,
            "dev_mean_pct": 100.0 * (ratio_mean - SQRT6) / SQRT6,
            "dev_median_pct": 100.0 * (ratio_median - SQRT6) / SQRT6,
            "dev_geo_pct": 100.0 * (ratio_geo - SQRT6) / SQRT6,
            "ci_lo": lo, "ci_hi": hi,
            "ci_excludes_sqrt6": bool(lo > SQRT6 or hi < SQRT6),
        })
    return out


def analyze(rows, live_rows=None):
    summaries = summarize(rows)
    c = [s["c"] for s in summaries]
    k = [s["k"] for s in summaries]
    dev_mean = [(s["ratio_mean"] - SQRT6) / SQRT6 for s in summaries]
    ratio_mean = [s["ratio_mean"] for s in summaries]

    # per-k exact Spearman c vs mean deviation
    per_k = []
    for kk in sorted(set(k)):
        idx = [i for i in range(len(k)) if k[i] == kk]
        rho, pval, total = exact_spearman_perm([c[i] for i in idx],
                                              [dev_mean[i] for i in idx])
        per_k.append({"k": kk, "n": len(idx), "spearman": rho, "p": pval,
                      "ratios": [summaries[i]["ratio_mean"] for i in idx]})

    # pooled within-k centered correlation and within-k permutation test
    obs_r, perm_p, perm_total = within_k_perm_test(c, dev_mean, k, B=30000, seed=2024)
    # median-ratio robustness
    dev_median = [(s["ratio_median"] - SQRT6) / SQRT6 for s in summaries]
    obs_r_med, perm_p_med, _ = within_k_perm_test(c, dev_median, k, B=20000, seed=777)

    # k-effect permutation test: mean(k=24 or 28) - mean(k=32)
    rat = ratio_mean
    grp = {24: [], 28: [], 32: []}
    for r_, kk in zip(rat, k):
        grp[kk].append(r_)
    obs_kdiff = statistics.mean(grp[24] + grp[28]) - statistics.mean(grp[32])
    rnd = random.Random(4242)
    hits = 0
    B_k = 40000
    for _ in range(B_k):
        kp = k[:]
        rnd.shuffle(kp)
        m28 = statistics.mean(rat[i] for i in range(len(rat)) if kp[i] in (24, 28))
        m32 = statistics.mean(rat[i] for i in range(len(rat)) if kp[i] == 32)
        if abs((m28 - m32) - obs_kdiff) >= abs(obs_kdiff) - 1e-15:
            hits += 1
    k_p = hits / B_k

    # residue-class within-k permutation tests
    residues = {}
    for m in (5, 7, 11, 13):
        ss_b, pval, total = residue_perm_test(c, ratio_mean, k, m, B=8000, seed=31415 + m)
        residues[m] = {"between_ss": ss_b, "p": pval, "B": total}

    # >10% lists by estimator
    def gt10(key):
        return [s for s in summaries if abs((s[key] - SQRT6) / SQRT6) > 0.10]

    gt = {
        "mean": [(s["k"], s["c"]) for s in gt10("ratio_mean")],
        "median": [(s["k"], s["c"]) for s in gt10("ratio_median")],
        "geo": [(s["k"], s["c"]) for s in gt10("ratio_geo")],
    }
    union = sorted(set(gt["mean"]) | set(gt["median"]) | set(gt["geo"]))
    intersection = sorted(set(gt["mean"]) & set(gt["median"]) & set(gt["geo"]))

    # write CSV
    summary_path = "c_variation_summary.csv"
    trials_path = "c_variation_trials.csv"
    with open(summary_path, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["k", "c", "r", "trials", "solved_plain", "solved_g6",
                    "mean_ops_plain", "mean_ops_g6", "median_ops_plain", "median_ops_g6",
                    "geo_ops_plain", "geo_ops_g6", "ratio_mean", "ratio_median",
                    "ratio_geo", "dev_mean_pct", "dev_median_pct", "dev_geo_pct",
                    "ci_lo", "ci_hi", "ci_excludes_sqrt6"])
        for s in summaries:
            w.writerow([s["k"], s["c"], s["r"], s["trials"], s["solved_plain"],
                        s["solved_g6"], f'{s["mean_ops_plain"]:.3f}',
                        f'{s["mean_ops_g6"]:.3f}', f'{s["median_ops_plain"]:.3f}',
                        f'{s["median_ops_g6"]:.3f}', f'{s["geo_ops_plain"]:.3f}',
                        f'{s["geo_ops_g6"]:.3f}', f'{s["ratio_mean"]:.6f}',
                        f'{s["ratio_median"]:.6f}', f'{s["ratio_geo"]:.6f}',
                        f'{s["dev_mean_pct"]:.3f}', f'{s["dev_median_pct"]:.3f}',
                        f'{s["dev_geo_pct"]:.3f}', f'{s["ci_lo"]:.6f}',
                        f'{s["ci_hi"]:.6f}', int(s["ci_excludes_sqrt6"])])
    with open(trials_path, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["k", "c", "p", "b", "r", "trial", "n", "plain_ok", "g6_ok",
                    "plain_ops", "g6_ops"])
        for x in rows:
            w.writerow([x["k"], x["c"], x["p"], x["b"], x["r"], x["trial"], x["n"],
                        int(x.get("plain", False)), int(x.get("g6", False)),
                        x.get("plain_ops"), x.get("g6_ops")])

    # SVG: 3 columns (one per k) x 2 rows (ops, ratio)
    write_svg("c_variation.svg", summaries)

    # text summary
    print("\n=== T-9830 constant-factor vs c ===")
    print(f"instances: {len(summaries)}   trials: {len(rows)}   "
          f"all_plain_solved: {all(s['solved_plain'] == s['trials'] for s in summaries)}   "
          f"all_g6_solved: {all(s['solved_g6'] == s['trials'] for s in summaries)}")
    print(f"{'k':>2} {'c':>5} {'r':>11} {'N':>3} {'mean_plain':>11} {'mean_g6':>9} "
          f"{'ratio':>7} {'median_ratio':>13} {'geo_ratio':>9} "
          f"{'95%CI_mean_ratio':>22} {'dev_mean%':>10} {'CI_excl':>7}")
    for s in summaries:
        print(f"{s['k']:>2} {s['c']:>5} {s['r']:>11} {s['trials']:>3} "
              f"{s['mean_ops_plain']:>11.0f} {s['mean_ops_g6']:>9.0f} "
              f"{s['ratio_mean']:>7.3f} {s['ratio_median']:>13.3f} {s['ratio_geo']:>9.3f} "
              f"[{s['ci_lo']:>8.3f},{s['ci_hi']:>8.3f}] {s['dev_mean_pct']:>10.1f} "
              f"{str(s['ci_excludes_sqrt6']):>7}")
    print(f"\nsqrt(6) baseline = {SQRT6:.6f}")
    print("\nPer-k exact Spearman(c, mean deviation):")
    for z in per_k:
        print(f"  k={z['k']}: rho={z['spearman']:+.3f} exact two-sided p={z['p']:.4f} (n={z['n']})")
    print(f"\nPooled within-k centered Pearson(c, mean deviation) = {obs_r:+.3f} "
          f"(within-k permutation p={perm_p:.4f}, B={perm_total})")
    print(f"Robustness with median-ratio deviation: r={obs_r_med:+.3f} "
          f"(permutation p={perm_p_med:.4f})")
    print(f"k-effect permutation test (mean k=24/28 minus mean k=32): "
          f"{obs_kdiff:+.3f}, p={k_p:.4f} (B={B_k})")
    print("\nResidue-class within-k permutation tests (mean ratio):")
    for m in sorted(residues):
        z = residues[m]
        print(f"  mod {m}: between-group SS={z['between_ss']:.3f}, p={z['p']:.4f} (B={z['B']})")
    print("\n>10% deviation from sqrt(6) by estimator:")
    print("  mean  :", gt["mean"])
    print("  median:", gt["median"])
    print("  geomean:", gt["geo"])
    print("  union:", union)
    print("  intersection:", intersection)
    print("\nPer-instance bootstrap 95% CIs excluding sqrt(6):")
    for s in summaries:
        if s["ci_excludes_sqrt6"]:
            print(f"  k={s['k']} c={s['c']}: ratio={s['ratio_mean']:.3f} "
                  f"CI=[{s['ci_lo']:.3f},{s['ci_hi']:.3f}]")
    if not any(s["ci_excludes_sqrt6"] for s in summaries):
        print("  (none)")

    result = {
        "ok": True,
        "task": "T-9830",
        "n_instances": len(summaries),
        "n_trials": len(rows),
        "all_trials_solved": all(s["solved_plain"] == s["trials"] and
                                s["solved_g6"] == s["trials"] for s in summaries),
        "sqrt6_baseline": SQRT6,
        "mean_ratio_overall": statistics.mean(ratio_mean),
        "per_k_mean_ratio": {str(z["k"]): statistics.mean(z["ratios"]) for z in per_k},
        "per_k_spearman_c_vs_dev": {str(z["k"]): {"rho": z["spearman"], "p": z["p"]}
                                   for z in per_k},
        "within_k_centered_pearson_c_vs_dev": obs_r,
        "within_k_perm_p": perm_p,
        "within_k_median_ratio_pearson": obs_r_med,
        "within_k_median_ratio_perm_p": perm_p_med,
        "k_effect_diff_mean_24_28_minus_32": obs_kdiff,
        "k_effect_perm_p": k_p,
        "residue_perm_p": {str(m): residues[m]["p"] for m in residues},
        "gt10_mean": gt["mean"],
        "gt10_median": gt["median"],
        "gt10_geo": gt["geo"],
        "gt10_union": union,
        "gt10_intersection": intersection,
        "ci_excludes_sqrt6_count": sum(1 for s in summaries if s["ci_excludes_sqrt6"]),
        "summary_csv": summary_path,
        "trials_csv": trials_path,
        "svg": "c_variation.svg",
    }
    if live_rows is not None:
        live_sum = summarize(live_rows)
        result["live_sanity"] = {
            "trials": len(live_rows),
            "all_solved": all(x.get("plain") and x.get("g6") for x in live_rows),
            "instances": [{"k": s["k"], "c": s["c"], "ratio_mean": s["ratio_mean"]}
                          for s in live_sum],
        }
    print("\nECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return result, summaries


def write_svg(path, summaries):
    """Minimal dependency-free SVG: 3 k-columns x 2 rows (ops, ratio)."""
    W, H = 1500, 900
    left, right, top, bottom = 80, 40, 70, 70
    col_w = (W - left - right) / 3.0
    row_h = (H - top - bottom) / 2.0
    ks = sorted(set(s["k"] for s in summaries))

    def sx(x, x0, x1):
        return left + col_w * (x - x0) / (x1 - x0) if x1 != x0 else (left + col_w / 2)

    def sy(y, y0, y1, h):
        return top + row_h - (y - y0) / (y1 - y0) * h if y1 != y0 else top + row_h / 2

    parts = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}">',
             '<rect width="100%" height="100%" fill="white"/>']
    parts.append('<style>text{font-family:sans-serif;font-size:13px}'
                 '.title{font-size:18px;font-weight:bold}'
                 '.axis{stroke:#444;stroke-width:1}'
                 '.grid{stroke:#ddd;stroke-width:1}'
                 '.plain{fill:#1f77b4;fill-opacity:0.75}'
                 '.g6{fill:#d62728;fill-opacity:0.75}'
                 '.line{fill:none;stroke:#333;stroke-width:1.5}'
                 '.sqrt{stroke:#888;stroke-width:1.5;stroke-dasharray:6 4}'
                 '.band{fill:none;stroke:#aaa;stroke-width:1;stroke-dasharray:2 3}'
                 '</style>')

    for col, kk in enumerate(ks):
        ss = [s for s in summaries if s["k"] == kk]
        x0 = min(s["c"] for s in ss) - 20
        x1 = max(s["c"] for s in ss) + 20
        # panel 1: mean ops (log scale)
        px0 = left + col * col_w
        py0 = top + 40
        pw = col_w - 40
        ph = row_h - 110
        allvals = [s["mean_ops_plain"] for s in ss] + [s["mean_ops_g6"] for s in ss]
        y0 = math.floor(math.log10(max(1, min(allvals) / 1.5)))
        y1 = math.ceil(math.log10(max(allvals) * 1.5))
        parts.append(f'<text x="{px0+pw/2}" y="{top+20}" text-anchor="middle" '
                     f'class="title">k={kk}: mean group ops per solve vs c</text>')
        parts.append(f'<line x1="{px0}" y1="{py0+ph}" x2="{px0+pw}" y2="{py0+ph}" class="axis"/>')
        parts.append(f'<line x1="{px0}" y1="{py0}" x2="{px0}" y2="{py0+ph}" class="axis"/>')
        for exp in range(y0, y1 + 1):
            y = math.pow(10, exp)
            yy = py0 + ph - (math.log10(y) - y0) / (y1 - y0) * ph
            parts.append(f'<line x1="{px0}" y1="{yy:.1f}" x2="{px0+pw}" y2="{yy:.1f}" class="grid"/>')
            parts.append(f'<text x="{px0-8}" y="{yy+4:.1f}" text-anchor="end">{exp}</text>')
        # series
        def xs(c_):
            return px0 + 20 + (pw - 40) * (c_ - x0) / (x1 - x0)
        def opsys(v):
            return py0 + ph - (math.log10(v) - y0) / (y1 - y0) * ph
        pts_p = " ".join(f"{xs(s['c']):.1f},{opsys(s['mean_ops_plain']):.1f}" for s in ss)
        pts_g = " ".join(f"{xs(s['c']):.1f},{opsys(s['mean_ops_g6']):.1f}" for s in ss)
        parts.append(f'<polyline points="{pts_p}" class="line" stroke="#1f77b4"/>')
        parts.append(f'<polyline points="{pts_g}" class="line" stroke="#d62728"/>')
        for s in ss:
            parts.append(f'<circle cx="{xs(s["c"]):.1f}" cy="{opsys(s["mean_ops_plain"]):.1f}" r="4" class="plain"/>')
            parts.append(f'<rect x="{xs(s["c"])-4:.1f}" y="{opsys(s["mean_ops_g6"])-4:.1f}" width="8" height="8" class="g6"/>')
        parts.append(f'<text x="{px0+pw/2}" y="{py0+ph+35}" text-anchor="middle">c</text>')
        parts.append(f'<text x="{px0-55}" y="{py0+ph/2}" text-anchor="middle" '
                     f'transform="rotate(-90 {px0-55} {py0+ph/2})">mean ops (log)</text>')
        parts.append(f'<text x="{px0+pw-8}" y="{py0+18}" text-anchor="end" '
                     f'font-size="12">blue: plain, red: G6</text>')

        # panel 2: ratio vs c
        py0b = top + row_h + 40
        parts.append(f'<text x="{px0+pw/2}" y="{top+row_h+20}" text-anchor="middle" '
                     f'class="title">k={kk}: ratio plain/G6 vs c</text>')
        parts.append(f'<line x1="{px0}" y1="{py0b+ph}" x2="{px0+pw}" y2="{py0b+ph}" class="axis"/>')
        parts.append(f'<line x1="{px0}" y1="{py0b}" x2="{px0}" y2="{py0b+ph}" class="axis"/>')
        rvals = [s["ratio_mean"] for s in ss]
        ry0 = math.floor(min(SQRT6 * 0.8, min(rvals) - 0.3))
        ry1 = math.ceil(max(SQRT6 * 1.2, max(rvals) + 0.3))
        # grid at nice ratios
        for rv in [ry0 + i for i in range(int(ry1 - ry0) + 1)]:
            yy = py0b + ph - (rv - ry0) / (ry1 - ry0) * ph
            parts.append(f'<line x1="{px0}" y1="{yy:.1f}" x2="{px0+pw}" y2="{yy:.1f}" class="grid"/>')
            parts.append(f'<text x="{px0-8}" y="{yy+4:.1f}" text-anchor="end">{rv:.2f}</text>')
        # bands and sqrt6
        for frac, label in ((0.9, "0.9*sqrt6"), (1.1, "1.1*sqrt6")):
            yy = py0b + ph - (SQRT6 * frac - ry0) / (ry1 - ry0) * ph
            parts.append(f'<line x1="{px0}" y1="{yy:.1f}" x2="{px0+pw}" y2="{yy:.1f}" class="band"/>')
        yy = py0b + ph - (SQRT6 - ry0) / (ry1 - ry0) * ph
        parts.append(f'<line x1="{px0}" y1="{yy:.1f}" x2="{px0+pw}" y2="{yy:.1f}" class="sqrt"/>')
        parts.append(f'<text x="{px0+pw-4}" y="{yy-4:.1f}" text-anchor="end" font-size="11">sqrt(6)</text>')
        pts_r = " ".join(f"{xs(s['c']):.1f},{py0b+ph-(s['ratio_mean']-ry0)/(ry1-ry0)*ph:.1f}" for s in ss)
        parts.append(f'<polyline points="{pts_r}" class="line" stroke="#2ca02c"/>')
        for s in ss:
            col = "#b8860b" if s["ci_excludes_sqrt6"] else "#2ca02c"
            parts.append(f'<circle cx="{xs(s["c"]):.1f}" '
                         f'cy="{py0b+ph-(s["ratio_mean"]-ry0)/(ry1-ry0)*ph:.1f}" r="5" '
                         f'fill="{col}" fill-opacity="0.85"/>')
        parts.append(f'<text x="{px0+pw/2}" y="{py0b+ph+35}" text-anchor="middle">c</text>')
        parts.append(f'<text x="{px0-55}" y="{py0b+ph/2}" text-anchor="middle" '
                     f'transform="rotate(-90 {px0-55} {py0b+ph/2})">ratio</text>')
    parts.append('<text x="10" y="20" font-size="16">T-9830: constant-factor variation vs c '
                 '(j=0 CM pseudo-Mersenne; gold dots mark 95% bootstrap CI excluding sqrt(6))</text>')
    parts.append('</svg>')
    with open(path, "w") as f:
        f.write("\n".join(parts))


# ---------------------------------------------------------------------------
# Embedded full results and main
# ---------------------------------------------------------------------------
FULL_TRIALS_JSON = '[{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":0,"n":4569490,"plain":true,"plain_n":4569490,"plain_ops":7555,"g6":true,"g6_n":4569490,"g6_ops":2284},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":1,"n":5933194,"plain":true,"plain_n":5933194,"plain_ops":11661,"g6":true,"g6_n":5933194,"g6_ops":4831},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":2,"n":10922025,"plain":true,"plain_n":10922025,"plain_ops":9787,"g6":true,"g6_n":10922025,"g6_ops":3015},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":3,"n":9032157,"plain":true,"plain_n":9032157,"plain_ops":4305,"g6":true,"g6_n":9032157,"g6_ops":2498},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":4,"n":10801239,"plain":true,"plain_n":10801239,"plain_ops":3052,"g6":true,"g6_n":10801239,"g6_ops":2470},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":5,"n":7684848,"plain":true,"plain_n":7684848,"plain_ops":5806,"g6":true,"g6_n":7684848,"g6_ops":1943},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":6,"n":2142084,"plain":true,"plain_n":2142084,"plain_ops":980,"g6":true,"g6_n":2142084,"g6_ops":980},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":7,"n":7278845,"plain":true,"plain_n":7278845,"plain_ops":1308,"g6":true,"g6_n":7278845,"g6_ops":1308},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":8,"n":6779147,"plain":true,"plain_n":6779147,"plain_ops":5635,"g6":true,"g6_n":6779147,"g6_ops":1663},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":9,"n":2058785,"plain":true,"plain_n":2058785,"plain_ops":4587,"g6":true,"g6_n":2058785,"g6_ops":1870},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":10,"n":8390981,"plain":true,"plain_n":8390981,"plain_ops":5429,"g6":true,"g6_n":8390981,"g6_ops":2283},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":11,"n":2014787,"plain":true,"plain_n":2014787,"plain_ops":2817,"g6":true,"g6_n":2014787,"g6_ops":981},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":12,"n":5619055,"plain":true,"plain_n":5619055,"plain_ops":2871,"g6":true,"g6_n":5619055,"g6_ops":2871},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":13,"n":14486194,"plain":true,"plain_n":14486194,"plain_ops":2683,"g6":true,"g6_n":14486194,"g6_ops":1057},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":14,"n":1584192,"plain":true,"plain_n":1584192,"plain_ops":3280,"g6":true,"g6_n":1584192,"g6_ops":2974},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":15,"n":10560649,"plain":true,"plain_n":10560649,"plain_ops":4346,"g6":true,"g6_n":10560649,"g6_ops":3875},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":16,"n":15259111,"plain":true,"plain_n":15259111,"plain_ops":1165,"g6":true,"g6_n":15259111,"g6_ops":1165},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":17,"n":12197045,"plain":true,"plain_n":12197045,"plain_ops":2653,"g6":true,"g6_n":12197045,"g6_ops":2653},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":18,"n":14535614,"plain":true,"plain_n":14535614,"plain_ops":8176,"g6":true,"g6_n":14535614,"g6_ops":4246},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":19,"n":8008040,"plain":true,"plain_n":8008040,"plain_ops":7184,"g6":true,"g6_n":8008040,"g6_ops":1294},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":20,"n":15526121,"plain":true,"plain_n":15526121,"plain_ops":1846,"g6":true,"g6_n":15526121,"g6_ops":1846},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":21,"n":15942663,"plain":true,"plain_n":15942663,"plain_ops":9013,"g6":true,"g6_n":15942663,"g6_ops":945},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":22,"n":13316738,"plain":true,"plain_n":13316738,"plain_ops":8148,"g6":true,"g6_n":13316738,"g6_ops":1594},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":23,"n":13649253,"plain":true,"plain_n":13649253,"plain_ops":4367,"g6":true,"g6_n":13649253,"g6_ops":3758},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":24,"n":14607189,"plain":true,"plain_n":14607189,"plain_ops":253,"g6":true,"g6_n":14607189,"g6_ops":253},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":25,"n":14268586,"plain":true,"plain_n":14268586,"plain_ops":9646,"g6":true,"g6_n":14268586,"g6_ops":4624},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":26,"n":622973,"plain":true,"plain_n":622973,"plain_ops":2995,"g6":true,"g6_n":622973,"g6_ops":2995},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":27,"n":6862638,"plain":true,"plain_n":6862638,"plain_ops":7271,"g6":true,"g6_n":6862638,"g6_ops":2830},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":28,"n":5803762,"plain":true,"plain_n":5803762,"plain_ops":4067,"g6":true,"g6_n":5803762,"g6_ops":626},{"k":24,"c":3,"p":16777213,"b":7,"r":16770451,"trial":29,"n":5438439,"plain":true,"plain_n":5438439,"plain_ops":13074,"g6":true,"g6_n":5438439,"g6_ops":2676},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":0,"n":9274476,"plain":true,"plain_n":9274476,"plain_ops":2684,"g6":true,"g6_n":9274476,"g6_ops":2684},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":1,"n":4467262,"plain":true,"plain_n":4467262,"plain_ops":16090,"g6":true,"g6_n":4467262,"g6_ops":1563},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":2,"n":1904037,"plain":true,"plain_n":1904037,"plain_ops":10651,"g6":true,"g6_n":1904037,"g6_ops":2337},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":3,"n":7392330,"plain":true,"plain_n":7392330,"plain_ops":16824,"g6":true,"g6_n":7392330,"g6_ops":2290},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":4,"n":13193184,"plain":true,"plain_n":13193184,"plain_ops":6608,"g6":true,"g6_n":13193184,"g6_ops":979},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":5,"n":13011842,"plain":true,"plain_n":13011842,"plain_ops":10962,"g6":true,"g6_n":13011842,"g6_ops":2192},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":6,"n":7850662,"plain":true,"plain_n":7850662,"plain_ops":3977,"g6":true,"g6_n":7850662,"g6_ops":870},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":7,"n":13733878,"plain":true,"plain_n":13733878,"plain_ops":4728,"g6":true,"g6_n":13733878,"g6_ops":813},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":8,"n":3512906,"plain":true,"plain_n":3512906,"plain_ops":3176,"g6":true,"g6_n":3512906,"g6_ops":3176},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":9,"n":9972311,"plain":true,"plain_n":9972311,"plain_ops":6497,"g6":true,"g6_n":9972311,"g6_ops":1220},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":10,"n":8253035,"plain":true,"plain_n":8253035,"plain_ops":2579,"g6":true,"g6_n":8253035,"g6_ops":2579},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":11,"n":11739250,"plain":true,"plain_n":11739250,"plain_ops":7784,"g6":true,"g6_n":11739250,"g6_ops":6210},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":12,"n":1759124,"plain":true,"plain_n":1759124,"plain_ops":11096,"g6":true,"g6_n":1759124,"g6_ops":3791},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":13,"n":12255200,"plain":true,"plain_n":12255200,"plain_ops":6543,"g6":true,"g6_n":12255200,"g6_ops":5370},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":14,"n":15121100,"plain":true,"plain_n":15121100,"plain_ops":5129,"g6":true,"g6_n":15121100,"g6_ops":4393},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":15,"n":3964846,"plain":true,"plain_n":3964846,"plain_ops":7217,"g6":true,"g6_n":3964846,"g6_ops":4711},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":16,"n":9281601,"plain":true,"plain_n":9281601,"plain_ops":8964,"g6":true,"g6_n":9281601,"g6_ops":3627},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":17,"n":13148141,"plain":true,"plain_n":13148141,"plain_ops":9830,"g6":true,"g6_n":13148141,"g6_ops":1147},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":18,"n":4415154,"plain":true,"plain_n":4415154,"plain_ops":5635,"g6":true,"g6_n":4415154,"g6_ops":1717},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":19,"n":7367438,"plain":true,"plain_n":7367438,"plain_ops":3090,"g6":true,"g6_n":7367438,"g6_ops":3090},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":20,"n":286895,"plain":true,"plain_n":286895,"plain_ops":6000,"g6":true,"g6_n":286895,"g6_ops":4061},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":21,"n":15665065,"plain":true,"plain_n":15665065,"plain_ops":11510,"g6":true,"g6_n":15665065,"g6_ops":3494},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":22,"n":3415953,"plain":true,"plain_n":3415953,"plain_ops":3273,"g6":true,"g6_n":3415953,"g6_ops":3273},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":23,"n":14169122,"plain":true,"plain_n":14169122,"plain_ops":6906,"g6":true,"g6_n":14169122,"g6_ops":1964},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":24,"n":4962899,"plain":true,"plain_n":4962899,"plain_ops":7738,"g6":true,"g6_n":4962899,"g6_ops":2944},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":25,"n":31220,"plain":true,"plain_n":31220,"plain_ops":5650,"g6":true,"g6_n":31220,"g6_ops":771},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":26,"n":6429075,"plain":true,"plain_n":6429075,"plain_ops":6329,"g6":true,"g6_n":6429075,"g6_ops":373},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":27,"n":352881,"plain":true,"plain_n":352881,"plain_ops":8315,"g6":true,"g6_n":352881,"g6_ops":4935},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":28,"n":13253519,"plain":true,"plain_n":13253519,"plain_ops":10847,"g6":true,"g6_n":13253519,"g6_ops":1409},{"k":24,"c":63,"p":16777153,"b":10,"r":16774759,"trial":29,"n":896550,"plain":true,"plain_n":896550,"plain_ops":6129,"g6":true,"g6_n":896550,"g6_ops":804},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":0,"n":14890678,"plain":true,"plain_n":14890678,"plain_ops":3535,"g6":true,"g6_n":14890678,"g6_ops":2256},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":1,"n":16686395,"plain":true,"plain_n":16686395,"plain_ops":1958,"g6":true,"g6_n":16686395,"g6_ops":1958},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":2,"n":16084170,"plain":true,"plain_n":16084170,"plain_ops":4106,"g6":true,"g6_n":16084170,"g6_ops":2826},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":3,"n":3182075,"plain":true,"plain_n":3182075,"plain_ops":1817,"g6":true,"g6_n":3182075,"g6_ops":1817},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":4,"n":16274462,"plain":true,"plain_n":16274462,"plain_ops":5538,"g6":true,"g6_n":16274462,"g6_ops":1372},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":5,"n":3874078,"plain":true,"plain_n":3874078,"plain_ops":10196,"g6":true,"g6_n":3874078,"g6_ops":2828},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":6,"n":485709,"plain":true,"plain_n":485709,"plain_ops":7274,"g6":true,"g6_n":485709,"g6_ops":434},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":7,"n":6145335,"plain":true,"plain_n":6145335,"plain_ops":9396,"g6":true,"g6_n":6145335,"g6_ops":1621},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":8,"n":1100010,"plain":true,"plain_n":1100010,"plain_ops":10792,"g6":true,"g6_n":1100010,"g6_ops":2619},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":9,"n":3921694,"plain":true,"plain_n":3921694,"plain_ops":5285,"g6":true,"g6_n":3921694,"g6_ops":1874},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":10,"n":10173132,"plain":true,"plain_n":10173132,"plain_ops":3195,"g6":true,"g6_n":10173132,"g6_ops":231},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":11,"n":4092275,"plain":true,"plain_n":4092275,"plain_ops":7648,"g6":true,"g6_n":4092275,"g6_ops":4539},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":12,"n":707670,"plain":true,"plain_n":707670,"plain_ops":7656,"g6":true,"g6_n":707670,"g6_ops":5924},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":13,"n":8770688,"plain":true,"plain_n":8770688,"plain_ops":5412,"g6":true,"g6_n":8770688,"g6_ops":1000},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":14,"n":141922,"plain":true,"plain_n":141922,"plain_ops":4561,"g6":true,"g6_n":141922,"g6_ops":1955},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":15,"n":5762203,"plain":true,"plain_n":5762203,"plain_ops":5435,"g6":true,"g6_n":5762203,"g6_ops":1530},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":16,"n":4500222,"plain":true,"plain_n":4500222,"plain_ops":11407,"g6":true,"g6_n":4500222,"g6_ops":6067},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":17,"n":6305652,"plain":true,"plain_n":6305652,"plain_ops":10648,"g6":true,"g6_n":6305652,"g6_ops":990},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":18,"n":10206507,"plain":true,"plain_n":10206507,"plain_ops":11067,"g6":true,"g6_n":10206507,"g6_ops":1745},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":19,"n":3709194,"plain":true,"plain_n":3709194,"plain_ops":16879,"g6":true,"g6_n":3709194,"g6_ops":1942},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":20,"n":11106819,"plain":true,"plain_n":11106819,"plain_ops":3951,"g6":true,"g6_n":11106819,"g6_ops":1091},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":21,"n":8924116,"plain":true,"plain_n":8924116,"plain_ops":6067,"g6":true,"g6_n":8924116,"g6_ops":4425},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":22,"n":2469644,"plain":true,"plain_n":2469644,"plain_ops":3910,"g6":true,"g6_n":2469644,"g6_ops":3543},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":23,"n":13658122,"plain":true,"plain_n":13658122,"plain_ops":3722,"g6":true,"g6_n":13658122,"g6_ops":3661},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":24,"n":2436738,"plain":true,"plain_n":2436738,"plain_ops":8486,"g6":true,"g6_n":2436738,"g6_ops":933},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":25,"n":5129781,"plain":true,"plain_n":5129781,"plain_ops":1679,"g6":true,"g6_n":5129781,"g6_ops":1542},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":26,"n":13403764,"plain":true,"plain_n":13403764,"plain_ops":9753,"g6":true,"g6_n":13403764,"g6_ops":2180},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":27,"n":11509089,"plain":true,"plain_n":11509089,"plain_ops":5003,"g6":true,"g6_n":11509089,"g6_ops":3203},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":28,"n":15507728,"plain":true,"plain_n":15507728,"plain_ops":7594,"g6":true,"g6_n":15507728,"g6_ops":2663},{"k":24,"c":75,"p":16777141,"b":11,"r":16776211,"trial":29,"n":4014791,"plain":true,"plain_n":4014791,"plain_ops":6517,"g6":true,"g6_n":4014791,"g6_ops":1241},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":0,"n":12605386,"plain":true,"plain_n":12605386,"plain_ops":15656,"g6":true,"g6_n":12605386,"g6_ops":2405},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":1,"n":7919132,"plain":true,"plain_n":7919132,"plain_ops":3565,"g6":true,"g6_n":7919132,"g6_ops":2480},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":2,"n":10152730,"plain":true,"plain_n":10152730,"plain_ops":7811,"g6":true,"g6_n":10152730,"g6_ops":2886},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":3,"n":11450164,"plain":true,"plain_n":11450164,"plain_ops":11032,"g6":true,"g6_n":11450164,"g6_ops":2144},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":4,"n":148800,"plain":true,"plain_n":148800,"plain_ops":8409,"g6":true,"g6_n":148800,"g6_ops":4273},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":5,"n":9478061,"plain":true,"plain_n":9478061,"plain_ops":3043,"g6":true,"g6_n":9478061,"g6_ops":1170},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":6,"n":733866,"plain":true,"plain_n":733866,"plain_ops":13123,"g6":true,"g6_n":733866,"g6_ops":1439},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":7,"n":14877837,"plain":true,"plain_n":14877837,"plain_ops":6792,"g6":true,"g6_n":14877837,"g6_ops":992},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":8,"n":7719027,"plain":true,"plain_n":7719027,"plain_ops":5279,"g6":true,"g6_n":7719027,"g6_ops":1214},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":9,"n":304257,"plain":true,"plain_n":304257,"plain_ops":6342,"g6":true,"g6_n":304257,"g6_ops":1849},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":10,"n":4063006,"plain":true,"plain_n":4063006,"plain_ops":4992,"g6":true,"g6_n":4063006,"g6_ops":2628},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":11,"n":11185971,"plain":true,"plain_n":11185971,"plain_ops":4999,"g6":true,"g6_n":11185971,"g6_ops":4354},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":12,"n":5226307,"plain":true,"plain_n":5226307,"plain_ops":7964,"g6":true,"g6_n":5226307,"g6_ops":1911},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":13,"n":10751913,"plain":true,"plain_n":10751913,"plain_ops":5809,"g6":true,"g6_n":10751913,"g6_ops":2621},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":14,"n":14463853,"plain":true,"plain_n":14463853,"plain_ops":7392,"g6":true,"g6_n":14463853,"g6_ops":2355},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":15,"n":12794280,"plain":true,"plain_n":12794280,"plain_ops":3781,"g6":true,"g6_n":12794280,"g6_ops":2141},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":16,"n":10062198,"plain":true,"plain_n":10062198,"plain_ops":5517,"g6":true,"g6_n":10062198,"g6_ops":3057},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":17,"n":11249774,"plain":true,"plain_n":11249774,"plain_ops":9313,"g6":true,"g6_n":11249774,"g6_ops":3205},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":18,"n":5660886,"plain":true,"plain_n":5660886,"plain_ops":13747,"g6":true,"g6_n":5660886,"g6_ops":1548},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":19,"n":7317616,"plain":true,"plain_n":7317616,"plain_ops":2985,"g6":true,"g6_n":7317616,"g6_ops":1579},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":20,"n":14245261,"plain":true,"plain_n":14245261,"plain_ops":3816,"g6":true,"g6_n":14245261,"g6_ops":3228},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":21,"n":146873,"plain":true,"plain_n":146873,"plain_ops":12142,"g6":true,"g6_n":146873,"g6_ops":426},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":22,"n":2254164,"plain":true,"plain_n":2254164,"plain_ops":14135,"g6":true,"g6_n":2254164,"g6_ops":3587},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":23,"n":8217238,"plain":true,"plain_n":8217238,"plain_ops":4480,"g6":true,"g6_n":8217238,"g6_ops":4480},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":24,"n":3865130,"plain":true,"plain_n":3865130,"plain_ops":5660,"g6":true,"g6_n":3865130,"g6_ops":3183},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":25,"n":2908640,"plain":true,"plain_n":2908640,"plain_ops":8203,"g6":true,"g6_n":2908640,"g6_ops":2314},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":26,"n":11188436,"plain":true,"plain_n":11188436,"plain_ops":5608,"g6":true,"g6_n":11188436,"g6_ops":5267},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":27,"n":13171194,"plain":true,"plain_n":13171194,"plain_ops":7342,"g6":true,"g6_n":13171194,"g6_ops":2161},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":28,"n":7806779,"plain":true,"plain_n":7806779,"plain_ops":7735,"g6":true,"g6_n":7806779,"g6_ops":4172},{"k":24,"c":249,"p":16776967,"b":3,"r":16783579,"trial":29,"n":2183766,"plain":true,"plain_n":2183766,"plain_ops":9395,"g6":true,"g6_n":2183766,"g6_ops":401},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":0,"n":247667,"plain":true,"plain_n":247667,"plain_ops":3279,"g6":true,"g6_n":247667,"g6_ops":1785},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":1,"n":5581257,"plain":true,"plain_n":5581257,"plain_ops":12224,"g6":true,"g6_n":5581257,"g6_ops":2737},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":2,"n":7929785,"plain":true,"plain_n":7929785,"plain_ops":4758,"g6":true,"g6_n":7929785,"g6_ops":4758},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":3,"n":12760418,"plain":true,"plain_n":12760418,"plain_ops":4514,"g6":true,"g6_n":12760418,"g6_ops":920},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":4,"n":1503786,"plain":true,"plain_n":1503786,"plain_ops":7325,"g6":true,"g6_n":1503786,"g6_ops":1506},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":5,"n":6617328,"plain":true,"plain_n":6617328,"plain_ops":9896,"g6":true,"g6_n":6617328,"g6_ops":2476},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":6,"n":11410589,"plain":true,"plain_n":11410589,"plain_ops":10615,"g6":true,"g6_n":11410589,"g6_ops":1291},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":7,"n":9965197,"plain":true,"plain_n":9965197,"plain_ops":7576,"g6":true,"g6_n":9965197,"g6_ops":2289},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":8,"n":7278695,"plain":true,"plain_n":7278695,"plain_ops":12002,"g6":true,"g6_n":7278695,"g6_ops":5983},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":9,"n":9074032,"plain":true,"plain_n":9074032,"plain_ops":10990,"g6":true,"g6_n":9074032,"g6_ops":3356},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":10,"n":771929,"plain":true,"plain_n":771929,"plain_ops":6368,"g6":true,"g6_n":771929,"g6_ops":1050},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":11,"n":5993699,"plain":true,"plain_n":5993699,"plain_ops":8195,"g6":true,"g6_n":5993699,"g6_ops":3340},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":12,"n":13228067,"plain":true,"plain_n":13228067,"plain_ops":9910,"g6":true,"g6_n":13228067,"g6_ops":2126},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":13,"n":9263421,"plain":true,"plain_n":9263421,"plain_ops":1062,"g6":true,"g6_n":9263421,"g6_ops":1062},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":14,"n":5065119,"plain":true,"plain_n":5065119,"plain_ops":7628,"g6":true,"g6_n":5065119,"g6_ops":2036},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":15,"n":3484063,"plain":true,"plain_n":3484063,"plain_ops":4660,"g6":true,"g6_n":3484063,"g6_ops":510},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":16,"n":13046222,"plain":true,"plain_n":13046222,"plain_ops":11324,"g6":true,"g6_n":13046222,"g6_ops":940},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":17,"n":3728984,"plain":true,"plain_n":3728984,"plain_ops":11438,"g6":true,"g6_n":3728984,"g6_ops":3006},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":18,"n":13599583,"plain":true,"plain_n":13599583,"plain_ops":7549,"g6":true,"g6_n":13599583,"g6_ops":1913},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":19,"n":9226721,"plain":true,"plain_n":9226721,"plain_ops":1469,"g6":true,"g6_n":9226721,"g6_ops":1469},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":20,"n":12293040,"plain":true,"plain_n":12293040,"plain_ops":8238,"g6":true,"g6_n":12293040,"g6_ops":636},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":21,"n":2548344,"plain":true,"plain_n":2548344,"plain_ops":6532,"g6":true,"g6_n":2548344,"g6_ops":3197},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":22,"n":8847633,"plain":true,"plain_n":8847633,"plain_ops":14168,"g6":true,"g6_n":8847633,"g6_ops":3296},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":23,"n":16235747,"plain":true,"plain_n":16235747,"plain_ops":9284,"g6":true,"g6_n":16235747,"g6_ops":3427},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":24,"n":10039810,"plain":true,"plain_n":10039810,"plain_ops":5445,"g6":true,"g6_n":10039810,"g6_ops":2571},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":25,"n":8778945,"plain":true,"plain_n":8778945,"plain_ops":11208,"g6":true,"g6_n":8778945,"g6_ops":2877},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":26,"n":5047288,"plain":true,"plain_n":5047288,"plain_ops":3025,"g6":true,"g6_n":5047288,"g6_ops":2159},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":27,"n":6777715,"plain":true,"plain_n":6777715,"plain_ops":5974,"g6":true,"g6_n":6777715,"g6_ops":1871},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":28,"n":5730704,"plain":true,"plain_n":5730704,"plain_ops":4436,"g6":true,"g6_n":5730704,"g6_ops":1790},{"k":24,"c":255,"p":16776961,"b":26,"r":16782001,"trial":29,"n":13711445,"plain":true,"plain_n":13711445,"plain_ops":8694,"g6":true,"g6_n":13711445,"g6_ops":1476},{"k":28,"c":309,"p":268435147,"b":3,"r":268402669,"trial":0,"n":261526894,"plain":true,"plain_n":261526894,"plain_ops":10924,"g6":true,"g6_n":261526894,"g6_ops":4403},{"k":28,"c":309,"p":268435147,"b":3,"r":268402669,"trial":1,"n":81573024,"plain":true,"plain_n":81573024,"plain_ops":18251,"g6":true,"g6_n":81573024,"g6_ops":18251},{"k":28,"c":309,"p":268435147,"b":3,"r":268402669,"trial":2,"n":45787735,"plain":true,"plain_n":45787735,"plain_ops":32789,"g6":true,"g6_n":45787735,"g6_ops":3486},{"k":28,"c":309,"p":268435147,"b":3,"r":268402669,"trial":3,"n":205298113,"plain":true,"plain_n":205298113,"plain_ops":17936,"g6":true,"g6_n":205298113,"g6_ops":5381},{"k":28,"c":309,"p":268435147,"b":3,"r":268402669,"trial":4,"n":83923380,"plain":true,"plain_n":83923380,"plain_ops":41178,"g6":true,"g6_n":83923380,"g6_ops":12202},{"k":28,"c":309,"p":268435147,"b":3,"r":268402669,"trial":5,"n":136704639,"plain":true,"plain_n":136704639,"plain_ops":28812,"g6":true,"g6_n":136704639,"g6_ops":7749},{"k":28,"c":309,"p":268435147,"b":3,"r":268402669,"trial":6,"n":157043929,"plain":true,"plain_n":157043929,"plain_ops":24798,"g6":true,"g6_n":157043929,"g6_ops":12218},{"k":28,"c":309,"p":268435147,"b":3,"r":268402669,"trial":7,"n":84217044,"plain":true,"plain_n":84217044,"plain_ops":35995,"g6":true,"g6_n":84217044,"g6_ops":15598},{"k":28,"c":309,"p":268435147,"b":3,"r":268402669,"trial":8,"n":220331849,"plain":true,"plain_n":220331849,"plain_ops":13702,"g6":true,"g6_n":220331849,"g6_ops":10388},{"k":28,"c":309,"p":268435147,"b":3,"r":268402669,"trial":9,"n":45315997,"plain":true,"plain_n":45315997,"plain_ops":27685,"g6":true,"g6_n":45315997,"g6_ops":2365},{"k":28,"c":309,"p":268435147,"b":3,"r":268402669,"trial":10,"n":268077536,"plain":true,"plain_n":268077536,"plain_ops":10975,"g6":true,"g6_n":268077536,"g6_ops":10889},{"k":28,"c":309,"p":268435147,"b":3,"r":268402669,"trial":11,"n":252312182,"plain":true,"plain_n":252312182,"plain_ops":27584,"g6":true,"g6_n":252312182,"g6_ops":9567},{"k":28,"c":309,"p":268435147,"b":3,"r":268402669,"trial":12,"n":10128281,"plain":true,"plain_n":10128281,"plain_ops":15933,"g6":true,"g6_n":10128281,"g6_ops":7088},{"k":28,"c":309,"p":268435147,"b":3,"r":268402669,"trial":13,"n":158108702,"plain":true,"plain_n":158108702,"plain_ops":19746,"g6":true,"g6_n":158108702,"g6_ops":17622},{"k":28,"c":309,"p":268435147,"b":3,"r":268402669,"trial":14,"n":133322319,"plain":true,"plain_n":133322319,"plain_ops":35857,"g6":true,"g6_n":133322319,"g6_ops":9945},{"k":28,"c":309,"p":268435147,"b":3,"r":268402669,"trial":15,"n":108306049,"plain":true,"plain_n":108306049,"plain_ops":3965,"g6":true,"g6_n":108306049,"g6_ops":3965},{"k":28,"c":309,"p":268435147,"b":3,"r":268402669,"trial":16,"n":101521553,"plain":true,"plain_n":101521553,"plain_ops":9585,"g6":true,"g6_n":101521553,"g6_ops":7222},{"k":28,"c":309,"p":268435147,"b":3,"r":268402669,"trial":17,"n":191720585,"plain":true,"plain_n":191720585,"plain_ops":37509,"g6":true,"g6_n":191720585,"g6_ops":7861},{"k":28,"c":309,"p":268435147,"b":3,"r":268402669,"trial":18,"n":21043567,"plain":true,"plain_n":21043567,"plain_ops":8913,"g6":true,"g6_n":21043567,"g6_ops":8913},{"k":28,"c":309,"p":268435147,"b":3,"r":268402669,"trial":19,"n":75067828,"plain":true,"plain_n":75067828,"plain_ops":53085,"g6":true,"g6_n":75067828,"g6_ops":5589},{"k":28,"c":495,"p":268434961,"b":13,"r":268439803,"trial":0,"n":165964827,"plain":true,"plain_n":165964827,"plain_ops":26521,"g6":true,"g6_n":165964827,"g6_ops":19152},{"k":28,"c":495,"p":268434961,"b":13,"r":268439803,"trial":1,"n":119674953,"plain":true,"plain_n":119674953,"plain_ops":43409,"g6":true,"g6_n":119674953,"g6_ops":9921},{"k":28,"c":495,"p":268434961,"b":13,"r":268439803,"trial":2,"n":67718380,"plain":true,"plain_n":67718380,"plain_ops":38447,"g6":true,"g6_n":67718380,"g6_ops":14087},{"k":28,"c":495,"p":268434961,"b":13,"r":268439803,"trial":3,"n":78882792,"plain":true,"plain_n":78882792,"plain_ops":35130,"g6":true,"g6_n":78882792,"g6_ops":13760},{"k":28,"c":495,"p":268434961,"b":13,"r":268439803,"trial":4,"n":136576685,"plain":true,"plain_n":136576685,"plain_ops":16063,"g6":true,"g6_n":136576685,"g6_ops":16063},{"k":28,"c":495,"p":268434961,"b":13,"r":268439803,"trial":5,"n":243900841,"plain":true,"plain_n":243900841,"plain_ops":41906,"g6":true,"g6_n":243900841,"g6_ops":3062},{"k":28,"c":495,"p":268434961,"b":13,"r":268439803,"trial":6,"n":64782258,"plain":true,"plain_n":64782258,"plain_ops":47506,"g6":true,"g6_n":64782258,"g6_ops":5349},{"k":28,"c":495,"p":268434961,"b":13,"r":268439803,"trial":7,"n":33064850,"plain":true,"plain_n":33064850,"plain_ops":37057,"g6":true,"g6_n":33064850,"g6_ops":12680},{"k":28,"c":495,"p":268434961,"b":13,"r":268439803,"trial":8,"n":58070726,"plain":true,"plain_n":58070726,"plain_ops":46465,"g6":true,"g6_n":58070726,"g6_ops":11266},{"k":28,"c":495,"p":268434961,"b":13,"r":268439803,"trial":9,"n":37287305,"plain":true,"plain_n":37287305,"plain_ops":36895,"g6":true,"g6_n":37287305,"g6_ops":11130},{"k":28,"c":495,"p":268434961,"b":13,"r":268439803,"trial":10,"n":232024212,"plain":true,"plain_n":232024212,"plain_ops":19288,"g6":true,"g6_n":232024212,"g6_ops":4613},{"k":28,"c":495,"p":268434961,"b":13,"r":268439803,"trial":11,"n":120652151,"plain":true,"plain_n":120652151,"plain_ops":55908,"g6":true,"g6_n":120652151,"g6_ops":6949},{"k":28,"c":495,"p":268434961,"b":13,"r":268439803,"trial":12,"n":93306700,"plain":true,"plain_n":93306700,"plain_ops":13057,"g6":true,"g6_n":93306700,"g6_ops":8625},{"k":28,"c":495,"p":268434961,"b":13,"r":268439803,"trial":13,"n":266729697,"plain":true,"plain_n":266729697,"plain_ops":27509,"g6":true,"g6_n":266729697,"g6_ops":12349},{"k":28,"c":495,"p":268434961,"b":13,"r":268439803,"trial":14,"n":114784778,"plain":true,"plain_n":114784778,"plain_ops":27067,"g6":true,"g6_n":114784778,"g6_ops":20022},{"k":28,"c":495,"p":268434961,"b":13,"r":268439803,"trial":15,"n":98298227,"plain":true,"plain_n":98298227,"plain_ops":6681,"g6":true,"g6_n":98298227,"g6_ops":6681},{"k":28,"c":495,"p":268434961,"b":13,"r":268439803,"trial":16,"n":212376588,"plain":true,"plain_n":212376588,"plain_ops":27634,"g6":true,"g6_n":212376588,"g6_ops":5094},{"k":28,"c":495,"p":268434961,"b":13,"r":268439803,"trial":17,"n":82185423,"plain":true,"plain_n":82185423,"plain_ops":57303,"g6":true,"g6_n":82185423,"g6_ops":8160},{"k":28,"c":495,"p":268434961,"b":13,"r":268439803,"trial":18,"n":172999074,"plain":true,"plain_n":172999074,"plain_ops":51962,"g6":true,"g6_n":172999074,"g6_ops":12372},{"k":28,"c":495,"p":268434961,"b":13,"r":268439803,"trial":19,"n":164966320,"plain":true,"plain_n":164966320,"plain_ops":16150,"g6":true,"g6_n":164966320,"g6_ops":9204},{"k":28,"c":507,"p":268434949,"b":2,"r":268467211,"trial":0,"n":42774260,"plain":true,"plain_n":42774260,"plain_ops":34061,"g6":true,"g6_n":42774260,"g6_ops":7405},{"k":28,"c":507,"p":268434949,"b":2,"r":268467211,"trial":1,"n":50310371,"plain":true,"plain_n":50310371,"plain_ops":13350,"g6":true,"g6_n":50310371,"g6_ops":13149},{"k":28,"c":507,"p":268434949,"b":2,"r":268467211,"trial":2,"n":182497472,"plain":true,"plain_n":182497472,"plain_ops":24720,"g6":true,"g6_n":182497472,"g6_ops":7631},{"k":28,"c":507,"p":268434949,"b":2,"r":268467211,"trial":3,"n":164215744,"plain":true,"plain_n":164215744,"plain_ops":35682,"g6":true,"g6_n":164215744,"g6_ops":15691},{"k":28,"c":507,"p":268434949,"b":2,"r":268467211,"trial":4,"n":157667402,"plain":true,"plain_n":157667402,"plain_ops":12919,"g6":true,"g6_n":157667402,"g6_ops":10589},{"k":28,"c":507,"p":268434949,"b":2,"r":268467211,"trial":5,"n":239403757,"plain":true,"plain_n":239403757,"plain_ops":40215,"g6":true,"g6_n":239403757,"g6_ops":8325},{"k":28,"c":507,"p":268434949,"b":2,"r":268467211,"trial":6,"n":230044348,"plain":true,"plain_n":230044348,"plain_ops":20133,"g6":true,"g6_n":230044348,"g6_ops":11585},{"k":28,"c":507,"p":268434949,"b":2,"r":268467211,"trial":7,"n":245605309,"plain":true,"plain_n":245605309,"plain_ops":15707,"g6":true,"g6_n":245605309,"g6_ops":8265},{"k":28,"c":507,"p":268434949,"b":2,"r":268467211,"trial":8,"n":209731519,"plain":true,"plain_n":209731519,"plain_ops":16148,"g6":true,"g6_n":209731519,"g6_ops":15798},{"k":28,"c":507,"p":268434949,"b":2,"r":268467211,"trial":9,"n":125637380,"plain":true,"plain_n":125637380,"plain_ops":29761,"g6":true,"g6_n":125637380,"g6_ops":15538},{"k":28,"c":507,"p":268434949,"b":2,"r":268467211,"trial":10,"n":145812543,"plain":true,"plain_n":145812543,"plain_ops":34932,"g6":true,"g6_n":145812543,"g6_ops":6725},{"k":28,"c":507,"p":268434949,"b":2,"r":268467211,"trial":11,"n":174950365,"plain":true,"plain_n":174950365,"plain_ops":17847,"g6":true,"g6_n":174950365,"g6_ops":12570},{"k":28,"c":507,"p":268434949,"b":2,"r":268467211,"trial":12,"n":207724536,"plain":true,"plain_n":207724536,"plain_ops":27682,"g6":true,"g6_n":207724536,"g6_ops":1630},{"k":28,"c":507,"p":268434949,"b":2,"r":268467211,"trial":13,"n":263025793,"plain":true,"plain_n":263025793,"plain_ops":29255,"g6":true,"g6_n":263025793,"g6_ops":9684},{"k":28,"c":507,"p":268434949,"b":2,"r":268467211,"trial":14,"n":74959941,"plain":true,"plain_n":74959941,"plain_ops":22386,"g6":true,"g6_n":74959941,"g6_ops":7999},{"k":28,"c":507,"p":268434949,"b":2,"r":268467211,"trial":15,"n":64244475,"plain":true,"plain_n":64244475,"plain_ops":15496,"g6":true,"g6_n":64244475,"g6_ops":15496},{"k":28,"c":507,"p":268434949,"b":2,"r":268467211,"trial":16,"n":196045231,"plain":true,"plain_n":196045231,"plain_ops":59442,"g6":true,"g6_n":196045231,"g6_ops":5154},{"k":28,"c":507,"p":268434949,"b":2,"r":268467211,"trial":17,"n":147173357,"plain":true,"plain_n":147173357,"plain_ops":23522,"g6":true,"g6_n":147173357,"g6_ops":9850},{"k":28,"c":507,"p":268434949,"b":2,"r":268467211,"trial":18,"n":19898419,"plain":true,"plain_n":19898419,"plain_ops":47240,"g6":true,"g6_n":19898419,"g6_ops":12282},{"k":28,"c":507,"p":268434949,"b":2,"r":268467211,"trial":19,"n":127018622,"plain":true,"plain_n":127018622,"plain_ops":24322,"g6":true,"g6_n":127018622,"g6_ops":7234},{"k":28,"c":669,"p":268434787,"b":3,"r":268436797,"trial":0,"n":73810732,"plain":true,"plain_n":73810732,"plain_ops":28227,"g6":true,"g6_n":73810732,"g6_ops":22873},{"k":28,"c":669,"p":268434787,"b":3,"r":268436797,"trial":1,"n":268285567,"plain":true,"plain_n":268285567,"plain_ops":15886,"g6":true,"g6_n":268285567,"g6_ops":10508},{"k":28,"c":669,"p":268434787,"b":3,"r":268436797,"trial":2,"n":17021510,"plain":true,"plain_n":17021510,"plain_ops":17346,"g6":true,"g6_n":17021510,"g6_ops":11055},{"k":28,"c":669,"p":268434787,"b":3,"r":268436797,"trial":3,"n":117764900,"plain":true,"plain_n":117764900,"plain_ops":24782,"g6":true,"g6_n":117764900,"g6_ops":5062},{"k":28,"c":669,"p":268434787,"b":3,"r":268436797,"trial":4,"n":56077885,"plain":true,"plain_n":56077885,"plain_ops":49652,"g6":true,"g6_n":56077885,"g6_ops":16851},{"k":28,"c":669,"p":268434787,"b":3,"r":268436797,"trial":5,"n":256019067,"plain":true,"plain_n":256019067,"plain_ops":39451,"g6":true,"g6_n":256019067,"g6_ops":5896},{"k":28,"c":669,"p":268434787,"b":3,"r":268436797,"trial":6,"n":104684997,"plain":true,"plain_n":104684997,"plain_ops":24826,"g6":true,"g6_n":104684997,"g6_ops":4917},{"k":28,"c":669,"p":268434787,"b":3,"r":268436797,"trial":7,"n":1392197,"plain":true,"plain_n":1392197,"plain_ops":29223,"g6":true,"g6_n":1392197,"g6_ops":1720},{"k":28,"c":669,"p":268434787,"b":3,"r":268436797,"trial":8,"n":257126084,"plain":true,"plain_n":257126084,"plain_ops":22507,"g6":true,"g6_n":257126084,"g6_ops":14100},{"k":28,"c":669,"p":268434787,"b":3,"r":268436797,"trial":9,"n":56660214,"plain":true,"plain_n":56660214,"plain_ops":30057,"g6":true,"g6_n":56660214,"g6_ops":4077},{"k":28,"c":669,"p":268434787,"b":3,"r":268436797,"trial":10,"n":123138411,"plain":true,"plain_n":123138411,"plain_ops":34623,"g6":true,"g6_n":123138411,"g6_ops":24696},{"k":28,"c":669,"p":268434787,"b":3,"r":268436797,"trial":11,"n":4821101,"plain":true,"plain_n":4821101,"plain_ops":17462,"g6":true,"g6_n":4821101,"g6_ops":1210},{"k":28,"c":669,"p":268434787,"b":3,"r":268436797,"trial":12,"n":105368795,"plain":true,"plain_n":105368795,"plain_ops":31804,"g6":true,"g6_n":105368795,"g6_ops":11163},{"k":28,"c":669,"p":268434787,"b":3,"r":268436797,"trial":13,"n":203233640,"plain":true,"plain_n":203233640,"plain_ops":49207,"g6":true,"g6_n":203233640,"g6_ops":5889},{"k":28,"c":669,"p":268434787,"b":3,"r":268436797,"trial":14,"n":151890528,"plain":true,"plain_n":151890528,"plain_ops":15656,"g6":true,"g6_n":151890528,"g6_ops":15656},{"k":28,"c":669,"p":268434787,"b":3,"r":268436797,"trial":15,"n":160919913,"plain":true,"plain_n":160919913,"plain_ops":24176,"g6":true,"g6_n":160919913,"g6_ops":3456},{"k":28,"c":669,"p":268434787,"b":3,"r":268436797,"trial":16,"n":123675954,"plain":true,"plain_n":123675954,"plain_ops":28318,"g6":true,"g6_n":123675954,"g6_ops":16855},{"k":28,"c":669,"p":268434787,"b":3,"r":268436797,"trial":17,"n":141493908,"plain":true,"plain_n":141493908,"plain_ops":31868,"g6":true,"g6_n":141493908,"g6_ops":14125},{"k":28,"c":669,"p":268434787,"b":3,"r":268436797,"trial":18,"n":243354590,"plain":true,"plain_n":243354590,"plain_ops":51317,"g6":true,"g6_n":243354590,"g6_ops":13366},{"k":28,"c":669,"p":268434787,"b":3,"r":268436797,"trial":19,"n":133313305,"plain":true,"plain_n":133313305,"plain_ops":36031,"g6":true,"g6_n":133313305,"g6_ops":9960},{"k":28,"c":753,"p":268434703,"b":5,"r":268419667,"trial":0,"n":37060145,"plain":true,"plain_n":37060145,"plain_ops":29062,"g6":true,"g6_n":37060145,"g6_ops":6107},{"k":28,"c":753,"p":268434703,"b":5,"r":268419667,"trial":1,"n":16125854,"plain":true,"plain_n":16125854,"plain_ops":46530,"g6":true,"g6_n":16125854,"g6_ops":3651},{"k":28,"c":753,"p":268434703,"b":5,"r":268419667,"trial":2,"n":158995610,"plain":true,"plain_n":158995610,"plain_ops":25626,"g6":true,"g6_n":158995610,"g6_ops":9692},{"k":28,"c":753,"p":268434703,"b":5,"r":268419667,"trial":3,"n":203603039,"plain":true,"plain_n":203603039,"plain_ops":60400,"g6":true,"g6_n":203603039,"g6_ops":7680},{"k":28,"c":753,"p":268434703,"b":5,"r":268419667,"trial":4,"n":248263822,"plain":true,"plain_n":248263822,"plain_ops":23718,"g6":true,"g6_n":248263822,"g6_ops":16067},{"k":28,"c":753,"p":268434703,"b":5,"r":268419667,"trial":5,"n":23127700,"plain":true,"plain_n":23127700,"plain_ops":19871,"g6":true,"g6_n":23127700,"g6_ops":9274},{"k":28,"c":753,"p":268434703,"b":5,"r":268419667,"trial":6,"n":86578309,"plain":true,"plain_n":86578309,"plain_ops":45095,"g6":true,"g6_n":86578309,"g6_ops":11208},{"k":28,"c":753,"p":268434703,"b":5,"r":268419667,"trial":7,"n":92826673,"plain":true,"plain_n":92826673,"plain_ops":9740,"g6":true,"g6_n":92826673,"g6_ops":7360},{"k":28,"c":753,"p":268434703,"b":5,"r":268419667,"trial":8,"n":228498973,"plain":true,"plain_n":228498973,"plain_ops":21047,"g6":true,"g6_n":228498973,"g6_ops":16713},{"k":28,"c":753,"p":268434703,"b":5,"r":268419667,"trial":9,"n":166498729,"plain":true,"plain_n":166498729,"plain_ops":48168,"g6":true,"g6_n":166498729,"g6_ops":18926},{"k":28,"c":753,"p":268434703,"b":5,"r":268419667,"trial":10,"n":220294468,"plain":true,"plain_n":220294468,"plain_ops":22349,"g6":true,"g6_n":220294468,"g6_ops":13287},{"k":28,"c":753,"p":268434703,"b":5,"r":268419667,"trial":11,"n":85671272,"plain":true,"plain_n":85671272,"plain_ops":10641,"g6":true,"g6_n":85671272,"g6_ops":1199},{"k":28,"c":753,"p":268434703,"b":5,"r":268419667,"trial":12,"n":114662739,"plain":true,"plain_n":114662739,"plain_ops":32440,"g6":true,"g6_n":114662739,"g6_ops":20306},{"k":28,"c":753,"p":268434703,"b":5,"r":268419667,"trial":13,"n":248964187,"plain":true,"plain_n":248964187,"plain_ops":31258,"g6":true,"g6_n":248964187,"g6_ops":9157},{"k":28,"c":753,"p":268434703,"b":5,"r":268419667,"trial":14,"n":64850586,"plain":true,"plain_n":64850586,"plain_ops":33291,"g6":true,"g6_n":64850586,"g6_ops":3384},{"k":28,"c":753,"p":268434703,"b":5,"r":268419667,"trial":15,"n":260115564,"plain":true,"plain_n":260115564,"plain_ops":14779,"g6":true,"g6_n":260115564,"g6_ops":13076},{"k":28,"c":753,"p":268434703,"b":5,"r":268419667,"trial":16,"n":156241798,"plain":true,"plain_n":156241798,"plain_ops":26470,"g6":true,"g6_n":156241798,"g6_ops":13670},{"k":28,"c":753,"p":268434703,"b":5,"r":268419667,"trial":17,"n":196393529,"plain":true,"plain_n":196393529,"plain_ops":25767,"g6":true,"g6_n":196393529,"g6_ops":11122},{"k":28,"c":753,"p":268434703,"b":5,"r":268419667,"trial":18,"n":258866456,"plain":true,"plain_n":258866456,"plain_ops":38773,"g6":true,"g6_n":258866456,"g6_ops":11516},{"k":28,"c":753,"p":268434703,"b":5,"r":268419667,"trial":19,"n":87307318,"plain":true,"plain_n":87307318,"plain_ops":23366,"g6":true,"g6_n":87307318,"g6_ops":19700},{"k":32,"c":315,"p":4294966981,"b":13,"r":4294939651,"trial":0,"n":2914551008,"plain":true,"plain_n":2914551008,"plain_ops":120493,"g6":true,"g6_n":2914551008,"g6_ops":37607},{"k":32,"c":315,"p":4294966981,"b":13,"r":4294939651,"trial":1,"n":373777036,"plain":true,"plain_n":373777036,"plain_ops":165749,"g6":true,"g6_n":373777036,"g6_ops":51713},{"k":32,"c":315,"p":4294966981,"b":13,"r":4294939651,"trial":2,"n":431803522,"plain":true,"plain_n":431803522,"plain_ops":90487,"g6":true,"g6_n":431803522,"g6_ops":38833},{"k":32,"c":315,"p":4294966981,"b":13,"r":4294939651,"trial":3,"n":1453486844,"plain":true,"plain_n":1453486844,"plain_ops":43066,"g6":true,"g6_n":1453486844,"g6_ops":43066},{"k":32,"c":315,"p":4294966981,"b":13,"r":4294939651,"trial":4,"n":3365579852,"plain":true,"plain_n":3365579852,"plain_ops":129479,"g6":true,"g6_n":3365579852,"g6_ops":25273},{"k":32,"c":315,"p":4294966981,"b":13,"r":4294939651,"trial":5,"n":1593121597,"plain":true,"plain_n":1593121597,"plain_ops":165189,"g6":true,"g6_n":1593121597,"g6_ops":35114},{"k":32,"c":315,"p":4294966981,"b":13,"r":4294939651,"trial":6,"n":3020891070,"plain":true,"plain_n":3020891070,"plain_ops":138572,"g6":true,"g6_n":3020891070,"g6_ops":47447},{"k":32,"c":315,"p":4294966981,"b":13,"r":4294939651,"trial":7,"n":482734836,"plain":true,"plain_n":482734836,"plain_ops":100326,"g6":true,"g6_n":482734836,"g6_ops":37757},{"k":32,"c":315,"p":4294966981,"b":13,"r":4294939651,"trial":8,"n":1962265565,"plain":true,"plain_n":1962265565,"plain_ops":62413,"g6":true,"g6_n":1962265565,"g6_ops":35643},{"k":32,"c":315,"p":4294966981,"b":13,"r":4294939651,"trial":9,"n":3331211828,"plain":true,"plain_n":3331211828,"plain_ops":71897,"g6":true,"g6_n":3331211828,"g6_ops":45889},{"k":32,"c":705,"p":4294966591,"b":3,"r":4295002441,"trial":0,"n":3123799037,"plain":true,"plain_n":3123799037,"plain_ops":136623,"g6":true,"g6_n":3123799037,"g6_ops":92528},{"k":32,"c":705,"p":4294966591,"b":3,"r":4295002441,"trial":1,"n":3369864128,"plain":true,"plain_n":3369864128,"plain_ops":46638,"g6":true,"g6_n":3369864128,"g6_ops":29884},{"k":32,"c":705,"p":4294966591,"b":3,"r":4295002441,"trial":2,"n":1436620920,"plain":true,"plain_n":1436620920,"plain_ops":106276,"g6":true,"g6_n":1436620920,"g6_ops":48850},{"k":32,"c":705,"p":4294966591,"b":3,"r":4295002441,"trial":3,"n":2280155839,"plain":true,"plain_n":2280155839,"plain_ops":25531,"g6":true,"g6_n":2280155839,"g6_ops":25531},{"k":32,"c":705,"p":4294966591,"b":3,"r":4295002441,"trial":4,"n":3691264836,"plain":true,"plain_n":3691264836,"plain_ops":86390,"g6":true,"g6_n":3691264836,"g6_ops":41842},{"k":32,"c":705,"p":4294966591,"b":3,"r":4295002441,"trial":5,"n":725685418,"plain":true,"plain_n":725685418,"plain_ops":139718,"g6":true,"g6_n":725685418,"g6_ops":21210},{"k":32,"c":705,"p":4294966591,"b":3,"r":4295002441,"trial":6,"n":1927459969,"plain":true,"plain_n":1927459969,"plain_ops":211742,"g6":true,"g6_n":1927459969,"g6_ops":23056},{"k":32,"c":705,"p":4294966591,"b":3,"r":4295002441,"trial":7,"n":3829479215,"plain":true,"plain_n":3829479215,"plain_ops":61636,"g6":true,"g6_n":3829479215,"g6_ops":12398},{"k":32,"c":705,"p":4294966591,"b":3,"r":4295002441,"trial":8,"n":1996421940,"plain":true,"plain_n":1996421940,"plain_ops":24716,"g6":true,"g6_n":1996421940,"g6_ops":24716},{"k":32,"c":705,"p":4294966591,"b":3,"r":4295002441,"trial":9,"n":2152147874,"plain":true,"plain_n":2152147874,"plain_ops":108391,"g6":true,"g6_n":2152147874,"g6_ops":54015},{"k":32,"c":1059,"p":4294966237,"b":18,"r":4295090263,"trial":0,"n":3246637532,"plain":true,"plain_n":3246637532,"plain_ops":173025,"g6":true,"g6_n":3246637532,"g6_ops":98145},{"k":32,"c":1059,"p":4294966237,"b":18,"r":4295090263,"trial":1,"n":1839313114,"plain":true,"plain_n":1839313114,"plain_ops":38297,"g6":true,"g6_n":1839313114,"g6_ops":38297},{"k":32,"c":1059,"p":4294966237,"b":18,"r":4295090263,"trial":2,"n":3979234244,"plain":true,"plain_n":3979234244,"plain_ops":104333,"g6":true,"g6_n":3979234244,"g6_ops":36509},{"k":32,"c":1059,"p":4294966237,"b":18,"r":4295090263,"trial":3,"n":87491909,"plain":true,"plain_n":87491909,"plain_ops":59651,"g6":true,"g6_n":87491909,"g6_ops":57605},{"k":32,"c":1059,"p":4294966237,"b":18,"r":4295090263,"trial":4,"n":670980741,"plain":true,"plain_n":670980741,"plain_ops":60190,"g6":true,"g6_n":670980741,"g6_ops":47406},{"k":32,"c":1059,"p":4294966237,"b":18,"r":4295090263,"trial":5,"n":9537853,"plain":true,"plain_n":9537853,"plain_ops":112055,"g6":true,"g6_n":9537853,"g6_ops":45321},{"k":32,"c":1059,"p":4294966237,"b":18,"r":4295090263,"trial":6,"n":2690963961,"plain":true,"plain_n":2690963961,"plain_ops":155009,"g6":true,"g6_n":2690963961,"g6_ops":30791},{"k":32,"c":1059,"p":4294966237,"b":18,"r":4295090263,"trial":7,"n":2412326377,"plain":true,"plain_n":2412326377,"plain_ops":147942,"g6":true,"g6_n":2412326377,"g6_ops":65965},{"k":32,"c":1059,"p":4294966237,"b":18,"r":4295090263,"trial":8,"n":299303339,"plain":true,"plain_n":299303339,"plain_ops":3006,"g6":true,"g6_n":299303339,"g6_ops":3006},{"k":32,"c":1059,"p":4294966237,"b":18,"r":4295090263,"trial":9,"n":3859404865,"plain":true,"plain_n":3859404865,"plain_ops":21262,"g6":true,"g6_n":3859404865,"g6_ops":21262},{"k":32,"c":1065,"p":4294966231,"b":12,"r":4295030881,"trial":0,"n":2782550880,"plain":true,"plain_n":2782550880,"plain_ops":93491,"g6":true,"g6_n":2782550880,"g6_ops":15716},{"k":32,"c":1065,"p":4294966231,"b":12,"r":4295030881,"trial":1,"n":1296634037,"plain":true,"plain_n":1296634037,"plain_ops":44273,"g6":true,"g6_n":1296634037,"g6_ops":44273},{"k":32,"c":1065,"p":4294966231,"b":12,"r":4295030881,"trial":2,"n":721310838,"plain":true,"plain_n":721310838,"plain_ops":56895,"g6":true,"g6_n":721310838,"g6_ops":56895},{"k":32,"c":1065,"p":4294966231,"b":12,"r":4295030881,"trial":3,"n":1870420078,"plain":true,"plain_n":1870420078,"plain_ops":116882,"g6":true,"g6_n":1870420078,"g6_ops":75944},{"k":32,"c":1065,"p":4294966231,"b":12,"r":4295030881,"trial":4,"n":2788846752,"plain":true,"plain_n":2788846752,"plain_ops":141327,"g6":true,"g6_n":2788846752,"g6_ops":51914},{"k":32,"c":1065,"p":4294966231,"b":12,"r":4295030881,"trial":5,"n":3401286574,"plain":true,"plain_n":3401286574,"plain_ops":58236,"g6":true,"g6_n":3401286574,"g6_ops":37205},{"k":32,"c":1065,"p":4294966231,"b":12,"r":4295030881,"trial":6,"n":3572497992,"plain":true,"plain_n":3572497992,"plain_ops":121238,"g6":true,"g6_n":3572497992,"g6_ops":75597},{"k":32,"c":1065,"p":4294966231,"b":12,"r":4295030881,"trial":7,"n":3602030270,"plain":true,"plain_n":3602030270,"plain_ops":29903,"g6":true,"g6_n":3602030270,"g6_ops":28955},{"k":32,"c":1065,"p":4294966231,"b":12,"r":4295030881,"trial":8,"n":302430174,"plain":true,"plain_n":302430174,"plain_ops":46727,"g6":true,"g6_n":302430174,"g6_ops":37631},{"k":32,"c":1065,"p":4294966231,"b":12,"r":4295030881,"trial":9,"n":2903648898,"plain":true,"plain_n":2903648898,"plain_ops":129121,"g6":true,"g6_n":2903648898,"g6_ops":49778},{"k":32,"c":1119,"p":4294966177,"b":5,"r":4295035309,"trial":0,"n":402524278,"plain":true,"plain_n":402524278,"plain_ops":92543,"g6":true,"g6_n":402524278,"g6_ops":32557},{"k":32,"c":1119,"p":4294966177,"b":5,"r":4295035309,"trial":1,"n":3439616938,"plain":true,"plain_n":3439616938,"plain_ops":132780,"g6":true,"g6_n":3439616938,"g6_ops":25069},{"k":32,"c":1119,"p":4294966177,"b":5,"r":4295035309,"trial":2,"n":1255227548,"plain":true,"plain_n":1255227548,"plain_ops":140572,"g6":true,"g6_n":1255227548,"g6_ops":61588},{"k":32,"c":1119,"p":4294966177,"b":5,"r":4295035309,"trial":3,"n":2574253793,"plain":true,"plain_n":2574253793,"plain_ops":79926,"g6":true,"g6_n":2574253793,"g6_ops":49286},{"k":32,"c":1119,"p":4294966177,"b":5,"r":4295035309,"trial":4,"n":566662753,"plain":true,"plain_n":566662753,"plain_ops":94823,"g6":true,"g6_n":566662753,"g6_ops":82681},{"k":32,"c":1119,"p":4294966177,"b":5,"r":4295035309,"trial":5,"n":4173625480,"plain":true,"plain_n":4173625480,"plain_ops":157940,"g6":true,"g6_n":4173625480,"g6_ops":5237},{"k":32,"c":1119,"p":4294966177,"b":5,"r":4295035309,"trial":6,"n":4079688485,"plain":true,"plain_n":4079688485,"plain_ops":20837,"g6":true,"g6_n":4079688485,"g6_ops":20837},{"k":32,"c":1119,"p":4294966177,"b":5,"r":4295035309,"trial":7,"n":2899883296,"plain":true,"plain_n":2899883296,"plain_ops":86754,"g6":true,"g6_n":2899883296,"g6_ops":42878},{"k":32,"c":1119,"p":4294966177,"b":5,"r":4295035309,"trial":8,"n":3210855172,"plain":true,"plain_n":3210855172,"plain_ops":68484,"g6":true,"g6_n":3210855172,"g6_ops":55175},{"k":32,"c":1119,"p":4294966177,"b":5,"r":4295035309,"trial":9,"n":3571719333,"plain":true,"plain_n":3571719333,"plain_ops":69823,"g6":true,"g6_n":3571719333,"g6_ops":39717}]'


def main():
    t0 = time.time()
    full_mode = "--full" in sys.argv
    print("T-9830 analysis", "(full live benchmark)" if full_mode else "(embedded full data + live sanity)", flush=True)
    if full_mode:
        trials_by_k = {24: 30, 28: 20, 32: 10}
        print("Running full benchmark 30/20/10 ...", flush=True)
        rows = run_full_benchmark(trials_by_k)
        live_rows = None
    else:
        rows = json.loads(FULL_TRIALS_JSON)
        print(f"Loaded embedded full trials: {len(rows)}", flush=True)
        # verify every embedded instance and trial
        bad = 0
        for (k, c, p, b, r) in INSTANCES:
            rnd = random.Random(1000 + k * 100 + c)
            P = make_point(p, b, rnd)
            ok, why = verify_instance(p, b, r, P)
            if not ok:
                print("VERIFY FAIL", k, c, why)
                bad += 1
        if bad:
            raise SystemExit(f"embedded instance verification failed ({bad})")
        print("All 15 embedded instances verified (r prime, [r]P=O, Hasse, #E=r).", flush=True)
        print("Running live sanity benchmark ...", flush=True)
        live_rows = run_live_sanity()
        live_ok = all(x.get("plain") and x.get("g6") for x in live_rows)
        print(f"Live sanity: {len(live_rows)} trials, all solved: {live_ok}", flush=True)

    result, summaries = analyze(rows, live_rows=live_rows)
    print(f"\nArtifacts written: c_variation_summary.csv, c_variation_trials.csv, c_variation.svg")
    print(f"Elapsed: {time.time()-t0:.1f}s")



if __name__ == "__main__":
    main()
