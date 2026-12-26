#!/usr/bin/env python3
"""T-9632: 6-fold automorphism-orbit factor-base 2-sum hit rate vs
interval and random negation-closed bases of equal size, j=0 curves.
Pure stdlib, deterministic."""
import json, math, random, statistics, time
from collections import Counter

t0 = time.time()
CURVES = [  # (p, b, r, beta) as tasked; all verified in code below
    (4003, 2, 4111, 822),
    (8011, 14, 8191, 7921),
    (12043, 5, 11827, 8879),
    (16069, 2, 15823, 14117),
]

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0: return False
        i += 2
    return True

def legendre(a, p):
    a %= p
    if a == 0: return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

def all_points(p, b):
    sq = {}
    for y in range(p):
        sq.setdefault(y * y % p, []).append(y)
    pts = []
    for x in range(p):
        for y in sq.get((x * x * x + b) % p, []):
            pts.append((x, y))
    return pts

def add(P, Q, p):  # a = 0
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0: return None
    lam = (3 * x1 * x1 * pow(2 * y1, -1, p) if P == Q
           else (y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def pair_sums(F, p):
    return {add(P, Q, p) for P in F for Q in F}

violations = 0
rows = []
for idx, (p, b, r, beta) in enumerate(CURVES, 1):
    # --- verify tasked curve data ---
    assert is_prime(p) and is_prime(r) and p % 3 == 1
    assert pow(beta, 3, p) == 1 and beta != 1
    count = p + 1 + sum(legendre(x**3 + b, p) for x in range(p))
    assert count == r, (count, r)
    pts = all_points(p, b)
    assert len(pts) == r - 1
    K = int(math.isqrt(r)) // 3 if False else int(math.floor(math.sqrt(r) / 3))
    M = 6 * K
    # --- orbits under (x,y) -> (beta^j x, +-y) ---
    seen, orbits = set(), []
    for P in pts:
        if P in seen: continue
        x, y = P
        orb = {(pow(beta, j, p) * x % p, s * y % p)
               for j in range(3) for s in (1, -1)}
        seen |= orb
        orbits.append(orb)
    if sum(len(o) for o in orbits) != r - 1: violations += 1
    size_hist = dict(Counter(len(o) for o in orbits))
    size6 = sorted((o for o in orbits if len(o) == 6),
                   key=lambda o: min(x for x, _ in o))
    F_orb = sorted(set().union(*size6[:K]))
    assert len(F_orb) == M
    # closure check
    s_orb = set(F_orb)
    for (x, y) in F_orb:
        for j in range(3):
            for s in (1, -1):
                if (pow(beta, j, p) * x % p, s * y % p) not in s_orb:
                    violations += 1
    # intra-orbit identity spot check: P + phi(P) + phi^2(P) = O
    for (x, y) in F_orb[:50]:
        acc = add(add((x, y), (beta * x % p, y), p),
                  (beta * beta % p * x % p, y), p)
        if acc is not None: violations += 1
    # --- interval base: smallest 3K valid x >= 1, both y ---
    valid_x = sorted({x for x, _ in pts if x >= 1})
    F_int = sorted((x, y) for (x, y) in pts if x in set(valid_x[:3 * K]))
    assert len(F_int) == M
    # --- targets: N=2000 seeded non-identity points ---
    rng_t = random.Random(9632 * 1000 + idx)
    targets = [pts[rng_t.randrange(len(pts))] for _ in range(2000)]
    # --- pair sums + hit rates ---
    def stats(F):
        S = pair_sums(F, p)
        hits = sum(1 for T in targets if T in S)
        return len(S), hits / len(targets)
    cov_orb, hit_orb = stats(F_orb)
    cov_int, hit_int = stats(F_int)
    pairs = [(x, y) for (x, y) in pts if y < p - y]
    rand_cov, rand_hit = [], []
    for seed in range(5):
        rng = random.Random(963200 + idx * 100 + seed)
        chosen = rng.sample(pairs, M // 2)
        F_rand = chosen + [(x, p - y) for (x, y) in chosen]
        assert len(F_rand) == M
        c, h = stats(F_rand)
        rand_cov.append(c); rand_hit.append(h)
    rows.append({
        "curve": f"E{idx}", "p": p, "b": b, "r": r, "beta": beta,
        "K": K, "M": M, "orbit_size_hist": size_hist,
        "cov_orb": cov_orb, "cov_orb_frac": round(cov_orb / r, 4),
        "hit_orb": round(hit_orb, 4),
        "cov_int": cov_int, "cov_int_frac": round(cov_int / r, 4),
        "hit_int": round(hit_int, 4),
        "cov_rand_mean": round(statistics.mean(rand_cov), 1),
        "cov_rand_frac": round(statistics.mean(rand_cov) / r, 4),
        "hit_rand_mean": round(statistics.mean(rand_hit), 4),
        "hit_rand_sd": round(statistics.pstdev(rand_hit), 4),
        "hit_orb_vs_rand_rel": round(hit_orb / statistics.mean(rand_hit) - 1, 4),
        "hit_orb_vs_int_rel": round(hit_orb / hit_int - 1, 4),
        "cov_orb_vs_rand_rel": round(cov_orb / statistics.mean(rand_cov) - 1, 4),
    })

within5 = all(abs(row["hit_orb_vs_rand_rel"]) <= 0.05 and
              abs(row["hit_orb_vs_int_rel"]) <= 0.05 for row in rows)
res = {"rows": rows, "all_hit_rates_within_5pct": within5,
       "violations": violations, "runtime_s": round(time.time() - t0, 2)}
print("ECDLP_RESULT_JSON " + json.dumps(res))
for row in rows:
    print(row["curve"], "p", row["p"], "K", row["K"], "M", row["M"],
          "hit_orb", row["hit_orb"], "hit_int", row["hit_int"],
          "hit_rand", row["hit_rand_mean"],
          "cov_orb/r", row["cov_orb_frac"], "cov_int/r", row["cov_int_frac"],
          "cov_rand/r", row["cov_rand_frac"])
print(json.dumps({"ok": violations == 0}))
