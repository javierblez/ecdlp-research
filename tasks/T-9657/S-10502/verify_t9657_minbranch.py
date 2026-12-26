#!/usr/bin/env python3
"""
Deterministic pure-stdlib census for T-9657 (R1079 fixed-jump-index 2-cycles).

Curves are general short-Weierstrass curves y^2 = x^3 + a*x + b over F_p with
a,b != 0 and nonzero discriminant.  Each curve carries a certified prime-order
subgroup <G> of order r.  For J in {32,256,1024,4096} we build a jump table
P_i = [k_i]G, run min-branch x-only walks (index = splitmix64(x) mod J, branch
= min x(S+P_i), x(S-P_i)), and measure:

  * index-collision pairs among N sampled subgroup points (frequency count per
    index, so O(N+J) instead of O(N^2));
  * completed cycles, 2-cycles, and fixed-index 2-cycles (idx(A) == idx(B));
  * tail lengths mu and cycle lengths lambda.

The statistical model is a Poisson model for fixed-index 2-cycles per walk
with rate lambda / J, i.e. the index-collision scaling 1/J.  Lambda is fitted
by Poisson MLE and a nonparametric bootstrap over walks gives a 95% interval
for the predicted per-J counts.  No asymptotic o(sqrt(r)) claim is made.
"""
import json
import math
import random
import sys
import time

SEED = 9657
J_LIST = [32, 256, 1024, 4096]
N_CENSUS = 20000
N_WALKS = 16
MAX_STEPS = 1500
N_CURVES = 6
TARGET_R_MIN = 1 << 14
TARGET_R_MAX = 1 << 17
BOOTSTRAP = 2000
MASK64 = (1 << 64) - 1


# ---------------------------------------------------------------------------
# number theory and curve utilities
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in small:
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


def qr_table(p: int):
    qr = bytearray(p)
    for v in range(p):
        qr[(v * v) % p] = 1
    return qr


def count_points(p: int, a: int, b: int, qr) -> int:
    n = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            n += 1
        elif qr[rhs]:
            n += 2
    return n


def factor(n: int):
    fac = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac.append(d)
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fac.append(n)
    return fac


def find_curve(seed: int, qr_cache: dict):
    """Find a general curve with a prime-order subgroup of size in range."""
    rnd = random.Random(seed)
    tries = 0
    while tries < 20000:
        tries += 1
        p = rnd.randrange(1 << 16, 1 << 18)
        if not is_prime(p):
            continue
        if p not in qr_cache:
            qr_cache[p] = qr_table(p)
        qr = qr_cache[p]
        a = rnd.randrange(1, p)
        b = rnd.randrange(1, p)
        if (4 * a * a * a + 27 * b * b * b) % p == 0:
            continue
        n = count_points(p, a, b, qr)
        fac = set(factor(n))
        cands = [f for f in fac if TARGET_R_MIN <= f < TARGET_R_MAX]
        if not cands:
            continue
        r = max(cands)
        return {"p": p, "a": a, "b": b, "n": n, "r": r}
    raise RuntimeError("curve search failed")


def add(P, Q, p: int, a: int):
    """Affine addition on y^2 = x^3 + a*x + b; None is the point at infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def mul(k: int, P, p: int, a: int):
    if P is None:
        return None
    k %= (p - 1)  # placeholder; caller passes order-aware scalar below
    R = None
    Q = P
    while k:
        if k & 1:
            R = add(R, Q, p, a)
        Q = add(Q, Q, p, a)
        k >>= 1
    return R


def mul_order(k: int, P, p: int, a: int, r: int):
    """Scalar multiplication in the prime-order subgroup (k mod r)."""
    if P is None:
        return None
    k %= r
    R = None
    Q = P
    while k:
        if k & 1:
            R = add(R, Q, p, a)
        Q = add(Q, Q, p, a)
        k >>= 1
    return R


def sqrt_mod(n: int, p: int):
    """Return a square root of n mod p, or None if n is a non-residue."""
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
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    y = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        y = (y * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return y


def base_point(curve, r: int):
    """Find a point G of exact prime order r."""
    p, a = curve["p"], curve["a"]
    n = curve["n"]
    d = n // r
    rnd = random.Random(curve["seed"] ^ 0x5EED)
    for _ in range(2000):
        x = rnd.randrange(p)
        rhs = (x * x * x + a * x + curve["b"]) % p
        y = sqrt_mod(rhs, p)
        if y is None:
            continue
        P = (x, y)
        G = mul_order(d, P, p, a, r)
        if G is not None:
            return G
    raise RuntimeError("no base point found")

# ---------------------------------------------------------------------------
# hashing and walks
# ---------------------------------------------------------------------------

def splitmix64(x: int) -> int:
    x = (x + 0x9E3779B97F4A7C15) & MASK64
    z = x
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return z ^ (z >> 31)


def make_jumps(curve, J: int, r: int):
    p, a = curve["p"], curve["a"]
    jumps = []
    for i in range(J):
        k = (splitmix64((curve["seed"] << 32) ^ (i * 0x9E3779B97F4A7C15) ^ J) % (r - 1)) + 1
        jumps.append(mul_order(k, curve["G"], p, a, r))
    return jumps


def walk(curve, jumps, J: int, max_steps: int, start_k: int):
    p, a = curve["p"], curve["a"]
    r = curve["r"]
    state = mul_order(start_k, curve["G"], p, a, r)
    seen = {state: 0}
    path = [state]
    for step in range(1, max_steps + 1):
        x = state[0]
        i = splitmix64(x) % J
        Pi = jumps[i]
        cp = add(state, Pi, p, a)
        cm = add(state, neg(Pi, p), p, a)
        if cp is None and cm is None:
            return {"completed": False, "reason": "both_candidates_infinity"}
        if cp is None:
            nxt = cm
        elif cm is None:
            nxt = cp
        elif cp[0] < cm[0]:
            nxt = cp
        elif cm[0] < cp[0]:
            nxt = cm
        else:
            nxt = cp if cp[1] <= cm[1] else cm
        if nxt in seen:
            mu = seen[nxt]
            lam = step - mu
            return {
                "completed": True,
                "mu": mu,
                "lambda": lam,
                "cycle_states": path[mu:mu + lam],
                "path_len": step,
            }
        seen[nxt] = step
        path.append(nxt)
        state = nxt
    return {"completed": False, "reason": "max_steps", "path_len": len(path)}


def random_point(curve, rnd: random.Random):
    p, a, b = curve["p"], curve["a"], curve["b"]
    for _ in range(100):
        x = rnd.randrange(p)
        y = sqrt_mod((x * x * x + a * x + b) % p, p)
        if y is not None:
            return (x, y)
    raise RuntimeError("could not sample a point")


def index_collision_counts(xs, J: int):
    freq = {}
    for x in xs:
        i = splitmix64(x) % J
        freq[i] = freq.get(i, 0) + 1
    pairs = sum(c * (c - 1) // 2 for c in freq.values())
    return pairs, freq


def poisson_cdf(k: int, mu: float) -> float:
    """P(X <= k) for X ~ Poisson(mu), pure stdlib."""
    if mu <= 0:
        return 1.0 if k >= 0 else 0.0
    term = math.exp(-mu)
    total = term
    for i in range(1, k + 1):
        term *= mu / i
        total += term
    return total


def poisson_quantile(q: float, mu: float) -> int:
    """Smallest k with P(X <= k) >= q."""
    if mu <= 0:
        return 0
    k = 0
    while poisson_cdf(k, mu) < q:
        k += 1
    return k


def poisson_predictive_interval(mu: float):
    return poisson_quantile(0.025, mu), poisson_quantile(0.975, mu)


def poisson_fit_and_bootstrap(per_J, curves_walks, B=BOOTSTRAP, seed=SEED + 1):
    """per_J: J -> dict(total_fixed2, total_walks, total_cycles, len2, len2_fixed, sum_mu, completed)
    curves_walks: J -> list of per-walk dicts (fixed2, completed)."""
    Js = sorted(per_J)
    num = sum(per_J[J]["total_fixed2"] for J in Js)
    den = sum(per_J[J]["total_walks"] / J for J in Js)
    lam = num / den if den > 0 else 0.0

    # nonparametric bootstrap over walks within each J
    rng = random.Random(seed)
    preds = {J: [] for J in Js}
    for _ in range(B):
        num_b = 0.0
        den_b = 0.0
        for J in Js:
            walks = curves_walks[J]
            sample = [rng.choice(walks) for _ in walks]
            yb = sum(w["fixed2"] for w in sample)
            wb = len(sample)
            num_b += yb
            den_b += wb / J
        lam_b = num_b / den_b if den_b > 0 else 0.0
        for J in Js:
            preds[J].append(lam_b * per_J[J]["total_walks"] / J)

    def ci(vals):
        vals = sorted(vals)
        lo = vals[int(0.025 * (len(vals) - 1))]
        hi = vals[int(0.975 * (len(vals) - 1))]
        return lo, hi

    out = {}
    for J in Js:
        obs = per_J[J]["total_fixed2"]
        pred = lam * per_J[J]["total_walks"] / J
        # exact Poisson upper limit for a zero observation (rule of three style)
        if obs == 0:
            # exact 95% upper limit for the Poisson mean count given 0 events
            upper_zero = 3.688879454
        else:
            upper_zero = None
        lo, hi = ci(preds[J])
        pred_lo, pred_hi = poisson_predictive_interval(pred)
        out[J] = {
            "observed_fixed2": obs,
            "model_lambda": lam,
            "predicted_fixed2": pred,
            "bootstrap95": [lo, hi],
            "predictive95_count": [pred_lo, pred_hi],
            "zero_count_poisson_upper": upper_zero,
            "total_walks": per_J[J]["total_walks"],
            "total_cycles": per_J[J]["total_cycles"],
            "len2": per_J[J]["len2"],
            "len2_fixed": per_J[J]["len2_fixed"],
            "sum_mu": per_J[J]["sum_mu"],
            "mean_mu": (per_J[J]["sum_mu"] / per_J[J]["total_cycles"]) if per_J[J]["total_cycles"] else None,
        }
    return out, lam


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main():
    t0 = time.time()
    rnd = random.Random(SEED)
    qr_cache = {}
    curves = []
    for seed in range(SEED, SEED + N_CURVES):
        c = find_curve(seed, qr_cache)
        c["seed"] = seed
        G = base_point(c, c["r"])
        # verify order
        p, a = c["p"], c["a"]
        if mul_order(c["r"], G, p, a, c["r"]) is not None:
            raise RuntimeError("base point order verification failed")
        c["G"] = G
        curves.append(c)

    per_J = {J: {"total_fixed2": 0, "total_walks": 0, "total_cycles": 0,
                 "len2": 0, "len2_fixed": 0, "sum_mu": 0} for J in J_LIST}
    curves_walks = {J: [] for J in J_LIST}
    census_rows = []

    for c in curves:
        # census: N_CENSUS random affine points on the curve, hashed by x.
        # The same sample is used for every J so the J-columns are directly comparable.
        rnd_c = random.Random(SEED * 1000003 + c["seed"])
        sample_xs = [rnd_c.randrange(c["p"]) for _ in range(N_CENSUS)]
        for J in J_LIST:
            pairs, freq = index_collision_counts(sample_xs, J)
            C = N_CENSUS * (N_CENSUS - 1) // 2
            # For independent uniform x1,x2 in F_p and a hash that is
            # uniform on distinct x-values:
            #   P(h(x1) == h(x2) mod J) = 1/J + (1 - 1/J)/p,
            # where the second term is the x1 == x2 duplicate term.
            p_coll = 1.0 / J + (1.0 - 1.0 / J) / c["p"]
            exp = C * p_coll
            var = C * p_coll * (1.0 - p_coll)
            z = (pairs - exp) / math.sqrt(var) if var > 0 else 0.0
            # Wilson interval for the per-pair collision probability p_coll
            denom = 1 + 4.0 / C
            center = (p_coll + 4.0 / (2 * C)) / denom
            half = 1.96 * math.sqrt(p_coll * (1 - p_coll) / C + 4.0 / (4 * C * C)) / denom
            census_rows.append({
                "curve_seed": c["seed"], "p": c["p"], "r": c["r"], "J": J,
                "N": N_CENSUS, "index_collision_pairs": pairs,
                "collision_prob_model": p_coll,
                "expected_uniform": exp, "z_vs_uniform": z,
                "collision_prob_wilson95": [max(0.0, center - half), min(1.0, center + half)],
                "index_frequency_max": max(freq.values()) if freq else 0,
            })

        # walks for each J; per-walk counters are accumulated into per_J once
        for J in J_LIST:
            jumps = make_jumps(c, J, c["r"])
            for w in range(N_WALKS):
                start_k = random.Random(SEED * 7919 + c["seed"] * 104729 + J * 100003 + w).randrange(1, c["r"])
                res = walk(c, jumps, J, MAX_STEPS, start_k)
                rec = {"J": J, "completed": res["completed"], "fixed2": 0}
                walk_mu = 0
                walk_len2 = 0
                walk_fixed2 = 0
                if res["completed"]:
                    walk_mu = res["mu"]
                    if res["lambda"] == 2:
                        walk_len2 = 1
                        states = res["cycle_states"]
                        i0 = splitmix64(states[0][0]) % J
                        i1 = splitmix64(states[1][0]) % J
                        if i0 == i1:
                            walk_fixed2 = 1
                rec["fixed2"] = walk_fixed2
                per_J[J]["total_fixed2"] += walk_fixed2
                per_J[J]["total_walks"] += 1
                if res["completed"]:
                    per_J[J]["total_cycles"] += 1
                    per_J[J]["len2"] += walk_len2
                    per_J[J]["len2_fixed"] += walk_fixed2
                    per_J[J]["sum_mu"] += walk_mu
                curves_walks[J].append(rec)

    model, lam = poisson_fit_and_bootstrap(per_J, curves_walks)

    # flattened per-J summary
    summary = []
    for J in J_LIST:
        m = model[J]
        summary.append({
            "J": J,
            "index_collision_pairs_total": sum(row["index_collision_pairs"] for row in census_rows if row["J"] == J),
            "index_collision_pairs_expected_total": sum(row["expected_uniform"] for row in census_rows if row["J"] == J),
            "walks": m["total_walks"],
            "completed_cycles": m["total_cycles"],
            "two_cycles": m["len2"],
            "fixed_index_two_cycles": m["len2_fixed"],
            "observed_fixed2": m["observed_fixed2"],
            "model_lambda": m["model_lambda"],
            "predicted_fixed2": m["predicted_fixed2"],
            "bootstrap95_predicted": m["bootstrap95"],
            "predictive95_count": m["predictive95_count"],
            "zero_count_poisson_upper": m["zero_count_poisson_upper"],
            "mean_tail_mu": m["mean_mu"],
        })

    result = {
        "ok": True,
        "seed": SEED,
        "description": "fixed-jump-index min-branch 2-cycle census on general prime-order curves",
        "parameters": {
            "J_list": J_LIST, "N_census": N_CENSUS, "N_walks_per_curve": N_WALKS,
            "max_steps": MAX_STEPS, "n_curves": N_CURVES, "bootstrap": BOOTSTRAP,
            "target_r_bits": [14, 17],
        },
        "curves": [{"seed": c["seed"], "p": c["p"], "a": c["a"], "b": c["b"],
                    "num_points": c["n"], "r": c["r"], "r_bits": c["r"].bit_length()}
                   for c in curves],
        "census_index_collisions": census_rows,
        "summary_by_J": summary,
        "model": {
            "name": "Poisson rate lambda / J per walk (index-collision scaling 1/J)",
            "lambda_mle": lam,
            "note": "Lambda is fitted by Poisson MLE; 95% mean intervals are nonparametric bootstrap percentiles over walks, and predictive95_count is the 95% Poisson interval for a new count. Zero observations additionally report the exact Poisson upper limit 3.6889 for the mean count.",
            "no_asymptotic_claim": True,
        },
        "runtime_seconds": round(time.time() - t0, 3),
    }
    print("curves: " + "; ".join(
        f"seed={c['seed']} p={c['p']} r={c['r']} ({c['r'].bit_length()} bits)" for c in curves))
    print("J    census_pairs(exp)   walks  cycles  2-cycles  fixed-idx 2-cycles  mean_mu  predicted(fixed2) [95% boot]")
    for row in summary:
        print(f"{row['J']:<5} {row['index_collision_pairs_total']:<6} "
              f"({row['index_collision_pairs_expected_total']:.1f})  "
              f"{row['walks']:<5} {row['completed_cycles']:<6} {row['two_cycles']:<8} "
              f"{row['fixed_index_two_cycles']:<11} "
              f"{(row['mean_tail_mu'] if row['mean_tail_mu'] is not None else float('nan')):<7} "
              f"{row['predicted_fixed2']:.3g} mean95={[round(x,3) for x in row['bootstrap95_predicted']]} "
              f"pred95={row['predictive95_count']}")
    print("model lambda MLE:", lam)
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
