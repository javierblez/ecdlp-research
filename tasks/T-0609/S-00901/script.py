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


def run_trial(r, s, hname, scheme, rng):
    salt = rng.randrange(1, 1 << 63) | 1
    h = hfun(hname, s if scheme != "skewed" else 1 << 16, salt)
    ms, table = build(scheme, s, r, rng)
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


def main():
    rng = random.Random(609)
    rows = []
    for bits in (20, 22):
        r = prime_near(1 << bits)
        norm = math.sqrt(math.pi * r / 2)
        for s in PARTS:
            for hn in HASHES:
                for sc in MULTS:
                    v = [run_trial(r, s, hn, sc, rng) / norm for _ in range(TRIALS)]
                    m = sum(v) / len(v)
                    sd = math.sqrt(sum((a - m) ** 2 for a in v) / (len(v) - 1))
                    rows.append({"bits": bits, "r": r, "s": s, "hash": hn, "mult": sc,
                                 "trials": TRIALS, "ratio": round(m, 4), "se": round(sd / math.sqrt(len(v)), 4)})
    for x in rows:
        print(json.dumps(x), file=sys.stderr)
    best = min(rows, key=lambda x: x["ratio"])
    # config is "below bound" only if ratio + 2*se < 0.90
    below = [x for x in rows if x["ratio"] + 2 * x["se"] < 0.90]
    summary = {"configs": len(rows), "min_ratio": best["ratio"], "min_cfg": best, "n_below_0.90": len(below),
               "mean_ratio": round(sum(x["ratio"] for x in rows) / len(rows), 4),
               "max_ratio": max(x["ratio"] for x in rows)}
    print(json.dumps(summary))
    print(json.dumps({"ok": len(below) == 0 and len(rows) >= 5 and all(x["trials"] >= 50 for x in rows)}))


if __name__ == "__main__":
    main()
