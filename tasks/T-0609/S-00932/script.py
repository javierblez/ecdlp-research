#!/usr/bin/env python3
"""T-0609: r-adding walk sweep. The cyclic group <P> of prime order r is isomorphic to Z/rZ,
so the walk x -> x + m[h(x)] is simulated exactly in Z/rZ (state = discrete log offset).
Steps = number of iterations until the first repeated state (tail + cycle), i.e. the
collision time of the iterated map, normalized by sqrt(pi*r/2). Deterministic seed."""
import json, math, random, sys

TRIALS = 100
PARTS = [8, 16, 20, 32, 64]
HASHES = ["low", "high", "double"]
MULTS = ["uniform", "skewed"]  # pow2 omitted: unrealizable, DLP steps are (c_i + d_i*n)*P with n unknown
MASK = (1 << 64) - 1


def is_prime(n):
    if n < 2: return False
    i = 2
    while i * i <= n:
        if n % i == 0: return False
        i += 1
    return True


def prime_near(n):
    while not is_prime(n): n += 1
    return n


def mix(x):
    # splitmix64 finalizer: models the x-coordinate of a group element as a pseudorandom function
    x = (x + 0x9E3779B97F4A7C15) & MASK
    x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) & MASK
    return x ^ (x >> 31)


def hfun(name, s, salt):
    # all variants use a strong mixer; they differ in which bits and salt select the partition
    if name == "low":
        return lambda x: mix(x ^ salt) % s
    if name == "high":
        return lambda x: (mix(x ^ salt) >> 32) % s
    return lambda x: mix(mix(x) ^ salt) % s


def build(scheme, s, r, rng):
    if scheme == "uniform":
        return [rng.randrange(1, r) for _ in range(s)], None
    if scheme == "pow2":
        return [pow(2, i, r) for i in range(s)], None
    # skewed: nonuniform partition weights, realised by a lookup table with geometric multiplicity
    ms = [rng.randrange(1, r) for _ in range(s)]
    table = []
    for i in range(s):
        table += [i] * (1 + (s - i) // 4)
    return ms, table


def run_trial(r, s, hname, scheme, rng, fixed=None):
    salt = rng.randrange(1, 1 << 63) | 1
    h = hfun(hname, s if (scheme != "skewed" and not (fixed and fixed.get("table"))) else 1 << 16, salt)
    ms, table = build(scheme, s, r, rng)
    if fixed is not None:
        if fixed.get('ms') is not None: ms = fixed['ms']
        if fixed.get('table') is not None: table = fixed['table']
    if table is None:
        pick = lambda x: ms[h(x)]
    else:
        L = len(table)
        pick = lambda x: ms[table[h(x) % L]]
    x = rng.randrange(r)
    seen = {x}
    n = 0
    while True:
        x = (x + pick(x)) % r
        n += 1
        if x in seen:
            return n
        seen.add(x)


def mean_se(v):
    m = sum(v) / len(v)
    sd = math.sqrt(sum((a - m) ** 2 for a in v) / (len(v) - 1))
    return m, sd / math.sqrt(len(v))


def sweep(rng, bits, parts, hashes, mults, trials):
    r = prime_near(1 << bits)
    norm = math.sqrt(math.pi * r / 2)
    out = []
    for s in parts:
        for hn in hashes:
            for sc in mults:
                v = [run_trial(r, s, hn, sc, rng) / norm for _ in range(trials)]
                m, se = mean_se(v)
                out.append({"kind": "sim", "bits": bits, "r": r, "s": s, "hash": hn, "mult": sc,
                            "trials": trials, "ratio": round(m, 4), "se": round(se, 4)})
    return out


def table_from(w, s):
    t = []
    for i in range(s):
        t += [i] * w[i]
    return t


def optimise(rng, bits, s, train_trials=30, iters=40, test_trials=300):
    """Hill-climb partition weights on training trials, then re-evaluate on fresh held-out trials."""
    r = prime_near(1 << bits)
    norm = math.sqrt(math.pi * r / 2)
    ms = [rng.randrange(1, r) for _ in range(s)]
    train_seed = rng.randrange(1 << 30)

    def score(w, trials, seed):
        rr = random.Random(seed)
        tab = table_from(w, s)
        return sum(run_trial(r, s, "low", "skewed", rr, {"ms": ms, "table": tab}) for _ in range(trials)) / trials / norm

    w = [1] * s
    best = score(w, train_trials, train_seed)
    for _ in range(iters):
        w2 = list(w)
        i = rng.randrange(s)
        w2[i] = max(1, min(8, w2[i] + rng.choice((-1, 1))))
        sc = score(w2, train_trials, train_seed)
        if sc < best:
            w, best = w2, sc
    held = [run_trial(r, s, "low", "skewed", random.Random(rng.randrange(1 << 30)), {"ms": ms, "table": table_from(w, s)}) / norm
            for _ in range(test_trials)]
    base = [run_trial(r, s, "low", "skewed", random.Random(rng.randrange(1 << 30)), {"ms": ms, "table": table_from([1] * s, s)}) / norm
            for _ in range(test_trials)]
    hm, hse = mean_se(held)
    bm, bse = mean_se(base)
    return {"kind": "opt_weights", "bits": bits, "r": r, "s": s, "train_best": round(best, 4), "weights": w,
            "heldout_ratio": round(hm, 4), "heldout_se": round(hse, 4),
            "uniform_weights_ratio": round(bm, 4), "uniform_se": round(bse, 4), "trials": test_trials}


def optimise_mult(rng, bits, s, cand=40, train_trials=15, test_trials=300):
    """Best-of-K random multiplier vectors on training trials, re-evaluated held-out."""
    r = prime_near(1 << bits)
    norm = math.sqrt(math.pi * r / 2)
    best = None
    for _ in range(cand):
        ms = [rng.randrange(1, r) for _ in range(s)]
        rr = random.Random(7)
        sc = sum(run_trial(r, s, "low", "uniform", rr, {"ms": ms}) for _ in range(train_trials)) / train_trials / norm
        if best is None or sc < best[0]:
            best = (sc, ms)
    held = [run_trial(r, s, "low", "uniform", random.Random(rng.randrange(1 << 30)), {"ms": best[1]}) / norm for _ in range(test_trials)]
    hm, hse = mean_se(held)
    return {"kind": "opt_mult", "bits": bits, "r": r, "s": s, "candidates": cand, "train_best": round(best[0], 4),
            "heldout_ratio": round(hm, 4), "heldout_se": round(hse, 4), "trials": test_trials}


# ---- real-curve validation (true point arithmetic, partition = x mod s) ----
def count_points(a, b, p):
    sm = 0
    e = (p - 1) // 2
    for x in range(p):
        v = (x * x * x + a * x + b) % p
        if v:
            sm += 1 if pow(v, e, p) == 1 else -1
    return p + 1 + sm


def eadd(P, Q, a, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def emul(k, P, a, p):
    R = None
    while k:
        if k & 1: R = eadd(R, P, a, p)
        P = eadd(P, P, a, p); k >>= 1
    return R


def curve_validation(rng, bits=20, parts=(8, 16, 32, 64), trials=60):
    while True:
        p = rng.randrange(1 << (bits - 1), 1 << bits)
        if p % 4 != 3 or not is_prime(p): continue
        for _ in range(40):
            a, b = rng.randrange(1, p), rng.randrange(1, p)
            if (4 * a ** 3 + 27 * b * b) % p == 0: continue
            N = count_points(a, b, p)
            if is_prime(N) and N != p: break
        else:
            continue
        break
    r = N
    norm = math.sqrt(math.pi * r / 2)

    def rand_point():
        while True:
            x = rng.randrange(p)
            v = (x ** 3 + a * x + b) % p
            y = pow(v, (p + 1) // 4, p)
            if v and y * y % p == v: return (x, y)

    rows = []
    for s in parts:
        v = []
        for _ in range(trials):
            pts = [rand_point() for _ in range(s)]  # r is prime so every point generates the group
            X = rand_point()
            seen = {X}
            n = 0
            while True:
                X = eadd(X, pts[X[0] % s] if X else pts[0], a, p)
                n += 1
                if X is None or X in seen: break
                seen.add(X)
            v.append(n / norm)
        m, se = mean_se(v)
        rows.append({"kind": "curve", "bits": bits, "p": p, "r": r, "s": s, "hash": "x mod s", "mult": "random points",
                     "trials": trials, "ratio": round(m, 4), "se": round(se, 4)})
    return rows


def main():
    rng = random.Random(609)
    rows = []
    rows += sweep(rng, 20, PARTS, HASHES, MULTS, 100)
    rows += sweep(rng, 22, PARTS, HASHES, MULTS, 100)
    rows += sweep(rng, 24, [8, 16, 32, 64], ["low", "high"], MULTS, 50)
    rows += sweep(rng, 28, [8, 16, 32, 64], ["low"], MULTS, 50)
    rows += sweep(rng, 32, [16, 32, 64], ["low"], MULTS, 50)
    opt = [optimise(rng, 20, s) for s in (8, 16, 32)] + [optimise_mult(rng, 20, s) for s in (8, 16, 32)]
    cur = curve_validation(rng)
    for x in rows + opt + cur:
        print(json.dumps(x), file=sys.stderr)
    with open("table.md", "w") as f:
        f.write("| kind | bits | s | hash | mult | trials | ratio | se |\n|---|---|---|---|---|---|---|---|\n")
        for x in rows + cur:
            f.write("| %s | %d | %d | %s | %s | %d | %.4f | %.4f |\n" % (x["kind"], x["bits"], x["s"], x["hash"], x["mult"], x["trials"], x["ratio"], x["se"]))
    sim = [x for x in rows]
    below = [x for x in sim + cur if x["ratio"] + 2 * x["se"] < 0.90]
    pooled = sum(x["ratio"] for x in sim) / len(sim)
    summary = {"sim_configs": len(sim), "curve_configs": len(cur), "pooled_sim_ratio": round(pooled, 4),
               "min_sim": min(sim, key=lambda x: x["ratio"]), "n_below_0.90_at_2se": len(below),
               "by_bits": {b: round(sum(x["ratio"] for x in sim if x["bits"] == b) / sum(1 for x in sim if x["bits"] == b), 4) for b in (20, 22, 24, 28, 32)},
               "curve_ratios": [(x["s"], x["ratio"], x["se"]) for x in cur],
               "opt": [{k: x[k] for k in x if k not in ("r",)} for x in opt]}
    print(json.dumps(summary))
    ok = (not below and len(sim) >= 5 and all(x["trials"] >= 50 for x in sim + cur)
          and all(x["heldout_ratio"] + 2 * x["heldout_se"] >= 0.90 for x in opt))
    print(json.dumps({"ok": ok}))


if __name__ == "__main__":
    main()
