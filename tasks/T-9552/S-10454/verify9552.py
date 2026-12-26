#!/usr/bin/env python3
"""T-9552: additive energy of interval x-coordinate factor bases F_B
versus negation-symmetric random subsets, on certified prime-order
curves E/F_p, p in [1009, 3001]. Pure stdlib, deterministic."""
import json, math, random, statistics, time

t0 = time.time()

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

def count_points(p, a, b):
    return p + 1 + sum(legendre(x * x * x + a * x + b, p) for x in range(p))

def all_points(p, a, b):
    pts = []
    sq = {}
    for y in range(p):
        sq.setdefault(y * y % p, []).append(y)
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in sq.get(rhs, []):
            pts.append((x, y))
    return pts

def add(P, Q, p, a):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0: return None
    if P == Q:
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def energy(A, p, a):
    """Exact E(A) = sum_R r_{A+A}(R)^2 by tabulating all ordered sums."""
    from collections import Counter
    c = Counter()
    for P in A:
        for Q in A:
            c[add(P, Q, p, a)] += 1
    E = sum(v * v for v in c.values())
    return E, c

# ---- deterministic curve selection: spread primes, smallest a,b ----
def find_curves():
    targets = [1009, 1500, 2000, 2500]
    general, j0 = [], []
    for t in targets:
        # general j not in {0,1728}: smallest prime p>=t, then smallest (a,b)
        p = t
        while not is_prime(p): p += 1
        found = None
        while found is None:
            for a in range(1, 60):
                for b in range(1, 60):
                    if (4 * a**3 + 27 * b * b) % p == 0: continue
                    r = count_points(p, a, b)
                    if is_prime(r):
                        found = (p, a, b, r); break
                if found: break
            if found is None:
                p += 1
                while not is_prime(p): p += 1
        general.append(found)
        # j=0: y^2=x^3+b, need p = 1 mod 3 for prime order > 2
        p = t
        while not (is_prime(p) and p % 3 == 1): p += 1
        found = None
        while found is None:
            for b in range(1, 200):
                r = count_points(p, 0, b)
                if is_prime(r):
                    found = (p, 0, b, r); break
            if found is None:
                p += 1
                while not (is_prime(p) and p % 3 == 1): p += 1
        j0.append(found)
    return general, j0

general, j0 = find_curves()
curves = [("general",) + c for c in general] + [("j0",) + c for c in j0]
assert len(curves) == 8
violations = 0
rows = []
for fam, p, a, b, r in curves:
    assert 1009 <= p <= 3001 and is_prime(p) and is_prime(r)
    j = (1728 * 4 * a**3 * pow(4 * a**3 + 27 * b * b, -1, p)) % p if a else 0
    if fam == "general":
        assert j not in (0, 1728), (p, a, b, j)
    else:
        assert a == 0 and j == 0
    pts = all_points(p, a, b)
    assert len(pts) == r - 1  # affine points; + infinity = r
    # generator annihilation spot check
    G = pts[0]; acc = None
    # r*G via double-and-add
    base, k = G, r
    while k:
        if k & 1: acc = add(acc, base, p, a)
        base = add(base, base, p, a); k >>= 1
    assert acc is None
    pairs = [(x, y) for (x, y) in pts if y < p - y]  # one per +- pair
    assert len(pairs) == (r - 1) // 2
    for B in (int(math.isqrt(p)), 2 * int(math.isqrt(p))):
        # task says floor(2 sqrt(p)); isqrt-based value can differ by <1;
        # use exact floor via math.sqrt check
        B = int(math.floor((1 if B == int(math.isqrt(p)) else 2) * math.sqrt(p)))
        FB = [(x, y) for (x, y) in pts if x < B]
        M = len(FB)
        assert M % 2 == 0  # negation-symmetric, no 2-torsion (r odd prime)
        E, c = energy(FB, p, a)
        # internal exact checks
        if sum(c.values()) != M * M: violations += 1
        if c[None] != M: violations += 1  # P+Q=O iff Q=-P
        if E < 2 * M * M - M: violations += 1  # trivial solutions
        rng = random.Random(9552 * 1000003 + p * 1009 + B)
        rand_E = []
        for _ in range(20):
            chosen = rng.sample(pairs, M // 2)
            A = chosen + [(x, p - y) for (x, y) in chosen]
            assert len(A) == M
            Er, cr = energy(A, p, a)
            if sum(cr.values()) != M * M or cr[None] != M: violations += 1
            rand_E.append(Er)
        mu = statistics.mean(rand_E)
        sd = statistics.pstdev(rand_E)
        rows.append({
            "family": fam, "p": p, "a": a, "b": b, "r": r, "j": j,
            "B": B, "M": M, "E_FB": E,
            "rand_mean": round(mu, 2), "rand_sd": round(sd, 2),
            "rand_min": min(rand_E), "rand_max": max(rand_E),
            "ratio": round(E / mu, 4),
            "z": round((E - mu) / sd, 3) if sd else None,
            "trivial_lb": 2 * M * M - M,
            "M4_over_r": round(M**4 / r, 1),
        })

sqrt_rows = [row for i, row in enumerate(rows) if i % 2 == 0]
within10 = [abs(row["ratio"] - 1) <= 0.10 for row in sqrt_rows]
res = {
    "curves": [{"family": f, "p": p, "a": a, "b": b, "r": r}
               for f, p, a, b, r in curves],
    "rows": rows,
    "sqrtB_ratios": [row["ratio"] for row in sqrt_rows],
    "sqrtB_all_within_10pct": all(within10),
    "sqrtB_within_10pct_count": sum(within10),
    "violations": violations,
    "runtime_s": round(time.time() - t0, 2),
}
print("ECDLP_RESULT_JSON " + json.dumps(res))
for row in rows:
    print(row["family"], "p", row["p"], "B", row["B"], "M", row["M"],
          "E", row["E_FB"], "mu", row["rand_mean"], "ratio", row["ratio"],
          "z", row["z"])
print(json.dumps({"ok": violations == 0}))
