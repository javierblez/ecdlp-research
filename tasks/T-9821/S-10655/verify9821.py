"""T-9821: 3-term relation yield of quadratic-map factor base x=t^2 mod p
vs 30 seeded random negation-symmetric factor bases, 4 prime-order curves
y^2=x^3+x+b. Pure stdlib, deterministic."""
import json, math, random
from itertools import combinations

CURVES = [(4001, 27, 4019), (8009, 77, 7919), (12007, 28, 12043), (16001, 26, 15859)]

def legendre(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)

def sqrt_mod(a, p):
    a %= p
    if a == 0: return 0
    q, s = p - 1, 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while legendre(z, p) != -1: z += 1
    M, c, t, R = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 1, t * t % p
        while t2 != 1: t2 = t2 * t2 % p; i += 1
        bb = pow(c, 1 << (M - i - 1), p)
        M, c, t, R = i, bb * bb % p, t * bb * bb % p, R * bb % p
    return R

def add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0: return None
    if P == Q: lam = (3 * x1 * x1 + 1) * pow(2 * y1, -1, p) % p
    else: lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def count_C(ds, r):
    """unordered triples of distinct indices with d1 +- d2 +- d3 = 0 mod r.
    Direct enumeration; cross-checked by pair-sum hashing in caller for F_sq."""
    C = 0
    S = set()
    for d in ds: S.add(d % r); S.add((-d) % r)
    # pair-sum method: triple {i,j,k} counts iff some signed sum zero.
    # Enumerate i<j, all 4 sign combos of d_i,d_j -> need d_k = -(s) for k>j distinct,
    # but a triple may be found via multiple pairs/signs; use set of triples.
    triples = set()
    idx_of = {}
    for i, d in enumerate(ds):
        idx_of.setdefault(d % r, i); idx_of.setdefault((-d) % r, i)
    for i, j in combinations(range(len(ds)), 2):
        for si in (1, -1):
            for sj in (1, -1):
                need = (-(si * ds[i] + sj * ds[j])) % r
                k = idx_of.get(need)
                if k is not None and k != i and k != j:
                    triples.add(tuple(sorted((i, j, k))))
    return len(triples)

def count_C_brute(ds, r):
    C = 0
    for i, j, k in combinations(range(len(ds)), 3):
        if any((ds[i] + e2 * ds[j] + e3 * ds[k]) % r == 0
               for e2 in (1, -1) for e3 in (1, -1)):
            C += 1
    return C

rows = []
for idx, (p, b, r) in enumerate(CURVES, 1):
    m = int(math.isqrt(r))
    # point count + generator (smallest x>=0 with 0<y<p/2)
    n_aff = 0; G = None
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        lg = legendre(rhs, p)
        if lg == -1: continue
        y = sqrt_mod(rhs, p)
        n_aff += 1 if y == 0 else 2
        if G is None and y != 0:
            G = (x, min(y, p - y))
    assert n_aff + 1 == r, (n_aff, r)
    # dlog table: point -> d
    dlog = {}
    P = None
    for d in range(r):
        if P is not None: dlog[P] = d
        P = add(P, G, p)
    assert P is None and len(dlog) == r - 1
    # F_sq: x = t^2 mod p, t=1,2,..., first m distinct valid x
    xs, seen, t = [], set(), 1
    while len(xs) < m:
        x = (t * t) % p; t += 1
        if x in seen: continue
        seen.add(x)
        rhs = (x * x * x + x + b) % p
        if legendre(rhs, p) == 1:
            xs.append(x)
    assert len(xs) == m and len(set(xs)) == m
    ds = []
    for x in xs:
        y = sqrt_mod((x * x * x + x + b) % p, p)
        ds.append(dlog[(x, y)])
    C_sq = count_C(ds, r)
    assert C_sq == count_C_brute(ds, r), "pair-sum vs brute mismatch"
    rng = random.Random(202640 + idx)
    Cs = []
    for _ in range(30):
        samp = rng.sample(range(1, (r - 1) // 2 + 1), m)
        Cs.append(count_C(samp, r))
    mu = sum(Cs) / 30
    sigma = math.sqrt(sum((c - mu) ** 2 for c in Cs) / 29)  # sample sd
    z = (C_sq - mu) / sigma if sigma > 0 else 0.0
    rows.append({"i": idx, "p": p, "b": b, "r": r, "m": m, "gen": list(G),
                 "C_sq": C_sq, "mu": mu, "sigma": sigma, "z": z,
                 "abs_z_gt_3": abs(z) > 3, "rand_Cs": Cs,
                 "rand_min": min(Cs), "rand_max": max(Cs)})
    print(f"E{idx} p={p} r={r} m={m} C_sq={C_sq} mu={mu:.3f} sigma={sigma:.3f} "
          f"z={z:+.3f} |z|>3: {abs(z) > 3}", flush=True)

above = sum(1 for row in rows if row["abs_z_gt_3"])
print(json.dumps({"ok": True, "rows": rows, "curves_abs_z_gt_3": above,
                  "criterion_at_least_3": above >= 3}))
