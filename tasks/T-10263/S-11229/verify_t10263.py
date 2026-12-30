#!/usr/bin/env python3
"""T-10263: structural cause of elevated negation-map 2-cycle rate?

Self-contained pure-stdlib experiment. Definitions (matching the precursor
measurement): E/F_p prime order r, canonical representative
canon(x,y) = (x, min(y, p-y)), partition j = x(X) mod L, step points R_j,
proposed step W = X + R_j. A "hit" (2-cycle condition) is
    y(W) > (p-1)/2  AND  x(W) mod L == j.
Fresh-step theory: residue repeat alone has probability ~1/L, the joint
hit ~1/(2L). This script measures, on the same 5-curve suite as the
precursor (p in [4733, 7963], each certified prime-order by direct point
counting here):
  1. exact enumeration over ALL canonical X (no sampling error), several
     seeded independent step sets per (curve, L), L in {8,16,32}:
     joint rate vs 1/(2L), residue-repeat rate vs 1/L, negation rate,
     Pearson correlation between x(X) mod L and x(W) mod L, mutual
     information of the conditional residue distribution, and an
     independent-j control (k drawn independently of X);
  2. random-pair (non-walk) sampling of canonical X with replacement;
  3. exact walk analysis over all starts via the functional graph
     f(X) = canon(X + R_{x(X) mod L}): hit-node density, fraction of
     starts ever entering a 2-cycle (basin), mean entry time, naive
     in-walk hit rate over fixed horizons T (counting steps after
     entry), and verification that post-entry steps are hits with
     probability exactly 1 (absorbing 2-cycle).
"""
import json, math, random, time
from collections import Counter

SEED = 20261230
CURVES = [(6373, 249, 4959, 6217), (7963, 7788, 5851, 8053),
          (4733, 3880, 2430, 4703), (5861, 2949, 400, 5939),
          (4889, 445, 2659, 4909)]
LS = (8, 16, 32)
REPS = 6          # independent step sets per (curve, L) for exact enumeration
RAND_N = 20000    # random-pair samples per (curve, L), rep-0 step set
HORIZONS = (10, 20, 50)


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1 if i == 2 else 2
    return True


def canon_points(p, a, b):
    """All canonical points (y <= (p-1)/2), and total group order."""
    canon = []
    order = 1  # identity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            order += 1
            canon.append((x, 0))
        elif pow(rhs, (p - 1) // 2, p) == 1:
            order += 2
            y = pow(rhs, (p + 1) // 4, p) if p % 4 == 3 else None
            if y is None:
                for yy in range(1, p):
                    if yy * yy % p == rhs:
                        y = yy
                        break
            canon.append((x, min(y, p - y)))
    return canon, order


def add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def mul(k, P, p, a):
    R = None
    while k:
        if k & 1:
            R = add(R, P, p, a)
        P = add(P, P, p, a)
        k >>= 1
    return R


def step_set(rng, L, r, G, p, a):
    return [mul(rng.randrange(1, r), G, p, a) for _ in range(L)]


def main():
    t0 = time.time()
    violations = []
    exact_cells = []     # per (curve, L, rep)
    random_cells = []    # per (curve, L)
    walk_cells = []      # per (curve, L), rep-0 step set, exact over all starts

    for ci, (p, a, b, r) in enumerate(CURVES):
        if not (is_prime(p) and is_prime(r)):
            violations.append(f"curve{ci} p/r not prime")
        canon, order = canon_points(p, a, b)
        if order != r:
            violations.append(f"curve{ci} order {order} != r {r}")
        if len(canon) != (r - 1) // 2:
            violations.append(f"curve{ci} canon count {len(canon)}")
        G = canon[0]
        if mul(r, G, p, a) is not None:
            violations.append(f"curve{ci} rG != O")
        index = {pt: i for i, pt in enumerate(canon)}
        half = (p - 1) // 2

        for L in LS:
            rep0_steps = None
            for rep in range(REPS):
                rng = random.Random(SEED + 100000 * ci + 1000 * L + rep)
                R = step_set(rng, L, r, G, p, a)
                if rep == 0:
                    rep0_steps = R
                joint = cond = neg = 0
                joint_ind = cond_ind = 0
                sa = sb = saa = sbb = sab = m = 0
                matrix = [[0] * L for _ in range(L)]  # [x(X)%L][x(W)%L]
                rng_ind = random.Random(SEED + 555000 + 100000 * ci + 1000 * L + rep)
                for X in canon:
                    j = X[0] % L
                    W = add(X, R[j], p, a)
                    if W is not None:
                        is_neg = W[1] > half
                        is_cond = (W[0] % L == j)
                        neg += is_neg
                        cond += is_cond
                        joint += is_neg and is_cond
                        A, B = j, W[0] % L
                        sa += A; sb += B; saa += A * A; sbb += B * B; sab += A * B
                        m += 1
                        matrix[A][B] += 1
                    # independent-j control: k independent of X
                    k = rng_ind.randrange(L)
                    W2 = add(X, R[k], p, a)
                    if W2 is not None:
                        cond_ind += (W2[0] % L == k)
                        joint_ind += (W2[1] > half) and (W2[0] % L == k)
                n = len(canon)
                cov = sab / m - (sa / m) * (sb / m)
                corr = cov / math.sqrt((saa / m - (sa / m) ** 2) *
                                       (sbb / m - (sb / m) ** 2))
                # mutual information (bits) between A = x(X)%L and B = x(W)%L
                row = [sum(matrix[i]) for i in range(L)]
                col = [sum(matrix[i][j] for i in range(L)) for j in range(L)]
                mi = 0.0
                for i in range(L):
                    for j in range(L):
                        c = matrix[i][j]
                        if c:
                            mi += (c / m) * math.log2(c * m / (row[i] * col[j]))
                # plug-in MI null bias for an L x L table with m samples
                mi_null = (L - 1) ** 2 / (2 * m * math.log(2))
                exact_cells.append({
                    "curve": ci, "p": p, "L": L, "rep": rep, "n": n,
                    "joint": joint / n, "cond": cond / n, "neg": neg / n,
                    "joint_ind": joint_ind / n, "cond_ind": cond_ind / n,
                    "corr": corr, "mi_bits": mi, "mi_null_bias": mi_null,
                    "mi_excess": mi - mi_null,
                })

            # --- random-pair (non-walk) sampling, rep-0 step set ---
            rng = random.Random(SEED + 777000 + 100000 * ci + 1000 * L)
            R = rep0_steps
            joint = cond = 0
            for _ in range(RAND_N):
                X = canon[rng.randrange(len(canon))]
                j = X[0] % L
                W = add(X, R[j], p, a)
                if W is not None:
                    cond += (W[0] % L == j)
                    joint += (W[1] > half) and (W[0] % L == j)
            random_cells.append({"curve": ci, "p": p, "L": L, "n": RAND_N,
                                 "joint": joint / RAND_N, "cond": cond / RAND_N,
                                 "joint_hits": joint})

            # --- exact walk analysis over all starts, rep-0 step set ---
            f = []
            hit = []
            for X in canon:
                j = X[0] % L
                W = add(X, R[j], p, a)
                if W is None:
                    hit.append(False)
                    f.append(-1)
                else:
                    hit.append(W[1] > half and W[0] % L == j)
                    f.append(index[(W[0], min(W[1], p - W[1]))])
            # absorbing-state verification: hit node -> partner also hit,
            # and f(f(X)) == X
            post_ok = 0
            hit_nodes = sum(hit)
            for i in range(len(canon)):
                if hit[i]:
                    if f[i] >= 0 and hit[f[i]] and f[f[i]] == i:
                        post_ok += 1
                    else:
                        violations.append(f"curve{ci} L{L} hit node {i} not 2-cycle")
            # entry time tau (first hit step, 1-based) for every start
            taus = []
            for s in range(len(canon)):
                cur, seen, tau = s, set(), None
                while True:
                    if hit[cur]:
                        tau = len(seen) + 1
                        break
                    if cur in seen or f[cur] == -1:
                        break
                    seen.add(cur)
                    cur = f[cur]
                taus.append(tau)
            entering = [t for t in taus if t is not None]
            naive = {}
            for T in HORIZONS:
                naive[str(T)] = (sum(max(0, T - t + 1) for t in entering)
                                 / (len(canon) * T))
            walk_cells.append({
                "curve": ci, "p": p, "L": L,
                "hit_node_density": hit_nodes / len(canon),
                "basin_frac": len(entering) / len(canon),
                "mean_tau_entering": sum(entering) / len(entering),
                "naive_rate": naive,
                "post_entry_hit_rate": post_ok / hit_nodes if hit_nodes else None,
            })

    # --- pooling ---
    pooled = {}
    for L in LS:
        ec = [c for c in exact_cells if c["L"] == L]
        rc = [c for c in random_cells if c["L"] == L]
        wc = [c for c in walk_cells if c["L"] == L]
        rand_hits = sum(c["joint_hits"] for c in rc)
        rand_n = sum(c["n"] for c in rc)
        theory_joint = 1.0 / (2 * L)
        z = ((rand_hits / rand_n) - theory_joint) / math.sqrt(
            theory_joint * (1 - theory_joint) / rand_n)
        pooled[str(L)] = {
            "exact_joint_mean": sum(c["joint"] for c in ec) / len(ec),
            "exact_joint_ratio_vs_1_over_2L":
                (sum(c["joint"] for c in ec) / len(ec)) / theory_joint,
            "exact_cond_mean": sum(c["cond"] for c in ec) / len(ec),
            "exact_cond_ratio_vs_1_over_L":
                (sum(c["cond"] for c in ec) / len(ec)) * L,
            "exact_neg_mean": sum(c["neg"] for c in ec) / len(ec),
            "exact_joint_ind_ratio":
                (sum(c["joint_ind"] for c in ec) / len(ec)) / theory_joint,
            "exact_cond_ind_ratio":
                (sum(c["cond_ind"] for c in ec) / len(ec)) * L,
            "corr_mean": sum(c["corr"] for c in ec) / len(ec),
            "corr_max_abs": max(abs(c["corr"]) for c in ec),
            "mi_bits_mean": sum(c["mi_bits"] for c in ec) / len(ec),
            "mi_null_bias_mean": sum(c["mi_null_bias"] for c in ec) / len(ec),
            "mi_excess_mean": sum(c["mi_excess"] for c in ec) / len(ec),
            "mi_excess_max": max(c["mi_excess"] for c in ec),
            "random_joint": rand_hits / rand_n,
            "random_joint_z_vs_1_over_2L": z,
            "random_cond_mean": sum(c["cond"] for c in rc) / len(rc),
            "walk_hit_node_density_mean":
                sum(c["hit_node_density"] for c in wc) / len(wc),
            "walk_basin_frac_mean": sum(c["basin_frac"] for c in wc) / len(wc),
            "walk_mean_tau_mean":
                sum(c["mean_tau_entering"] for c in wc) / len(wc),
            "walk_naive_rate_mean": {
                T: sum(c["naive_rate"][T] for c in wc) / len(wc)
                for T in map(str, HORIZONS)},
            "theory_joint_1_over_2L": theory_joint,
            "theory_cond_1_over_L": 1.0 / L,
        }

    # --- verdict checks (fresh-step rates match theory; no correlation;
    #     naive in-walk counting is inflated by the absorbing state) ---
    checks = {}
    for L in LS:
        q = pooled[str(L)]
        checks[f"L{L}_exact_joint_ratio_in_0.85_1.15"] = \
            0.85 <= q["exact_joint_ratio_vs_1_over_2L"] <= 1.15
        checks[f"L{L}_exact_cond_ratio_in_0.85_1.15"] = \
            0.85 <= q["exact_cond_ratio_vs_1_over_L"] <= 1.15
        checks[f"L{L}_independent_j_matches"] = \
            0.85 <= q["exact_joint_ind_ratio"] <= 1.15
        checks[f"L{L}_corr_mean_abs_lt_0.02"] = abs(q["corr_mean"]) < 0.02
        checks[f"L{L}_random_joint_abs_z_lt_3"] = \
            abs(q["random_joint_z_vs_1_over_2L"]) < 3
        checks[f"L{L}_naive_T20_gt_3x_theory"] = \
            q["walk_naive_rate_mean"]["20"] > 3 * q["theory_joint_1_over_2L"]
    checks["post_entry_hit_rate_is_1_everywhere"] = all(
        c["post_entry_hit_rate"] == 1.0 for c in walk_cells)
    ok = all(checks.values()) and not violations

    out = {
        "ok": ok, "task": "T-10263", "seed": SEED,
        "runtime_s": round(time.time() - t0, 2),
        "curves": [{"p": p, "a": a, "b": b, "r": r} for (p, a, b, r) in CURVES],
        "reps_exact": REPS, "random_n_per_cell": RAND_N,
        "pooled_by_L": pooled,
        "walk_cells": walk_cells,
        "random_cells": random_cells,
        "exact_joint_range": [min(c["joint"] for c in exact_cells),
                              max(c["joint"] for c in exact_cells)],
        "checks": checks, "violations": violations,
        "conclusion": ("refutes structural-correlation hypothesis: fresh-step "
                       "joint rate = 1/(2L) and residue-repeat = 1/L with "
                       "near-zero correlation; elevated in-walk rates are an "
                       "absorbing-state counting artifact (post-entry hit "
                       "rate exactly 1)"),
    }
    print(json.dumps(out, indent=1))
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": ok}))


if __name__ == "__main__":
    main()
