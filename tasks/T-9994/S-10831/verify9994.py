#!/usr/bin/env python3
"""T-9994: exact 4-fold additive energy of smallest-x subsets S_x vs
random negation-symmetric subsets, 4 prime-order curves. Pure stdlib,
deterministic. E(S)=#{(P1,P2,P3,P4) in S^4: P1+P2=P3+P4} computed in
Z/rZ via pair-sum histogram E=sum_c hist[c]^2; dlogs of S_x points by
BSGS. Parseval cross-check on a small curve via exact DFT (complex)."""
import cmath, json, math, random

def is_prime(n):
    if n < 2: return False
    i = 2
    while i * i <= n:
        if n % i == 0: return False
        i += 1 if i == 2 else 2
    return True

def add(p, a, P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0: return None
    if P == Q: lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else: lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def mul(p, a, k, P):  # unreduced scalar
    R = None
    while k:
        if k & 1: R = add(p, a, R, P)
        P = add(p, a, P, P); k >>= 1
    return R

def certify(p, a, b):
    assert is_prime(p) and a % p and b % p
    disc = (4 * a ** 3 + 27 * b ** 2) % p
    assert disc != 0
    j = 1728 * 4 * a ** 3 * pow(disc, -1, p) % p
    assert j not in (0, 1728 % p)
    sq = {}
    for y in range(p): sq.setdefault((y * y) % p, []).append(y)
    pts_by_x = {}
    r = 1
    for x in range(p):
        ys = sq.get((x * x * x + a * x + b) % p, [])
        if ys: pts_by_x[x] = ys; r += len(ys)
    assert is_prime(r) and r != p, (p, r)
    # generator: smallest x, 0<y<p/2
    gx = min(x for x, ys in pts_by_x.items() if any(0 < y < p / 2 for y in ys))
    gy = min(y for y in pts_by_x[gx] if 0 < y < p / 2)
    G = (gx, gy)
    assert mul(p, a, r, G) is None
    assert mul(p, a, r - 1, G) == (gx, (-gy) % p)
    return r, j, G, pts_by_x

def dlogs_bsgs(p, a, r, G, targets):
    m = math.isqrt(r) + 1
    baby = {}
    cur = None
    for j in range(m):
        baby[cur] = j
        cur = add(p, a, cur, G)
    mG = mul(p, a, m, G)
    neg_mG = (mG[0], (-mG[1]) % p)
    out = []
    for Q in targets:
        cur = Q; found = None
        for i in range(m + 1):
            if cur in baby:
                found = (i * m + baby[cur]) % r
                break
            cur = add(p, a, cur, neg_mG)
        assert found is not None and mul(p, a, found, G) == Q
        out.append(found)
    return out

def energy(S, r):
    hist = {}
    for x in S:
        for y in S:
            s = (x + y) % r
            hist[s] = hist.get(s, 0) + 1
    assert sum(hist.values()) == len(S) ** 2
    return sum(c * c for c in hist.values())

# Parseval cross-check, small curve p=101 a=7 b=4 r=97
r0, j0, G0, px0 = certify(101, 7, 4)
assert r0 == 97
m0 = int(2 * r0 ** (1 / 3))
xs0 = sorted(px0)[:m0]
pts0 = [(x, y) for x in xs0 for y in px0[x]]
S0 = dlogs_bsgs(101, 7, r0, G0, pts0)
E0 = energy(S0, r0)
hat4 = 0.0
for xi in range(r0):
    h = sum(cmath.exp(-2j * math.pi * xi * s / r0) for s in S0)
    hat4 += abs(h) ** 4
E0_parseval = hat4 / r0
assert abs(E0_parseval - E0) < 1e-6, (E0, E0_parseval)
# brute-force quadruple check too
brute = sum(1 for a1 in S0 for a2 in S0 for a3 in S0 for a4 in S0
            if (a1 + a2 - a3 - a4) % r0 == 0)
assert brute == E0
print(f"small curve p=101 r=97 m={m0} E={E0} parseval={E0_parseval:.6f} brute={brute} OK")

rows = []
for i, (p, a, b) in enumerate([(20011, 1, 36), (30011, 1, 15),
                               (40009, 1, 12), (60013, 2, 22)], 1):
    r, j, G, pts_by_x = certify(p, a, b)
    m = int(2 * r ** (1 / 3))
    while (m + 1) ** 3 <= 8 * r: m += 1
    while m ** 3 > 8 * r: m -= 1
    xs = sorted(pts_by_x)[:m]
    pts = [(x, y) for x in xs for y in pts_by_x[x]]
    assert len(pts) == 2 * m and all(y != 0 for _, y in pts)
    S = dlogs_bsgs(p, a, r, G, pts)
    assert len(set(S)) == 2 * m
    assert set(S) == {(-s) % r for s in S}  # negation-symmetric
    E = energy(S, r)
    rng = random.Random(999400 + i)
    rand_E = []
    for _ in range(40):
        reps = rng.sample(range(1, (r - 1) // 2 + 1), m)
        Sr = reps + [r - t for t in reps]
        rand_E.append(energy(Sr, r))
    mu = sum(rand_E) / 40
    sigma = math.sqrt(sum((e - mu) ** 2 for e in rand_E) / 40)  # ddof=0
    z = (E - mu) / sigma
    rows.append({"i": i, "p": p, "a": a, "b": b, "r": r, "j": j, "m": m,
                 "E": E, "mu": mu, "sigma": sigma, "ratio": E / mu, "z": z,
                 "rand_min": min(rand_E), "rand_max": max(rand_E)})
    print(f"E{i} p={p} a={a} b={b} r={r} m={m} E={E} mu={mu:.2f} "
          f"sigma={sigma:.2f} ratio={E/mu:.4f} z={z:+.3f} "
          f"rand[{min(rand_E)},{max(rand_E)}]")

n_sup = sum(1 for x in rows if x["z"] > 3.0)
if n_sup >= 2:
    verdict = "supports"
elif all(abs(x["z"]) < 3.0 for x in rows) and all(0.95 <= x["ratio"] <= 1.05 for x in rows):
    verdict = "refutes"
else:
    verdict = "inconclusive"
res = {"ok": True, "verdict": verdict, "rows": rows,
       "parseval_small": {"p": 101, "r": 97, "E": E0},
       "n_z_gt_3": n_sup}
print("ECDLP_RESULT_JSON: " + json.dumps(res))
