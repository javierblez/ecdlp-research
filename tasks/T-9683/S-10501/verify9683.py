#!/usr/bin/env python3
"""T-9683: LLL shortest-vector norm of 6-dim dlog relation lattices,
smallest-x points vs random tuples, on 4 prime-order curves.

Own pure-stdlib implementation: exact LLL (delta=3/4) with Fraction
Gram-Schmidt. Curves y^2=x^3+x+b over F_p, order verified by brute-force
count; generator = smallest x, canonical y in [0,(p-1)/2]; dlog table by
iterated multiples. Relation lattice basis as specified in the task
(det = r). T=50 random 6-tuples per curve, single random.Random(20261226)
stream, curves in order E1..E4, sampled without replacement from
{1,...,r-1}. Every reduced row verified in the lattice.
Prints ECDLP_RESULT_JSON {...} then {"ok": true}.
"""
import json, math, random, statistics
from fractions import Fraction

CURVES = [(4001, 27, 4019), (8009, 77, 7919), (12007, 28, 12043), (16001, 26, 15859)]
M, T, SEED = 6, 50, 20261226

def add(Pt, Qt, p):
    if Pt is None: return Qt
    if Qt is None: return Pt
    x1, y1 = Pt; x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 + 1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def is_prime(n):
    if n < 2: return False
    i = 2
    while i * i <= n:
        if n % i == 0: return False
        i += 1 if i == 2 else 2
    return True

def canonical_points(p, b):
    """All affine points with canonical y in [0,(p-1)/2], sorted by x.
    Also returns total group order."""
    pts, order = [], 1
    sq = {y * y % p: y for y in range(1, p // 2 + 1)}
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        if rhs == 0:
            order += 1; pts.append((x, 0))
        elif pow(rhs, (p - 1) // 2, p) == 1:
            order += 2
            pts.append((x, sq[rhs]))
    return pts, order

def lll(B, delta=Fraction(3, 4)):
    """Exact LLL on row basis B (list of int lists). Returns reduced basis."""
    B = [row[:] for row in B]
    n = len(B)
    def gs():
        mu = [[Fraction(0)] * n for _ in range(n)]
        Bstar, norms = [], []
        for i in range(n):
            v = [Fraction(x) for x in B[i]]
            for j in range(i):
                mu[i][j] = sum(Fraction(B[i][k]) * Bstar[j][k] for k in range(n)) / norms[j]
                v = [v[k] - mu[i][j] * Bstar[j][k] for k in range(n)]
            Bstar.append(v)
            norms.append(sum(x * x for x in v))
        return mu, norms
    k = 1
    while k < n:
        mu, norms = gs()
        for j in range(k - 1, -1, -1):
            q = round(mu[k][j])  # Fraction round: banker's at .5, still |mu|<=1/2
            if q:
                B[k] = [B[k][i] - q * B[j][i] for i in range(n)]
                mu, norms = gs()
        if norms[k] >= (delta - mu[k][k - 1] ** 2) * norms[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            k = max(k - 1, 1)
    return B

def relation_gamma(d, r):
    """LLL-reduce relation lattice of d (len 6); return (||b1||, gamma, basis)."""
    d1inv = pow(d[0], -1, r)
    B = [[r] + [0] * 5]
    for j in range(1, 6):
        row = [0] * 6
        row[0] = (-d[j] * d1inv) % r
        row[j] = 1
        B.append(row)
    red = lll(B)
    for c in red:
        assert sum(c[j] * d[j] for j in range(6)) % r == 0, (c, d)
    # det check via integer Bareiss on reduced basis
    A = [row[:] for row in red]; det_sign = 1; prev = 1
    for i in range(5):
        if A[i][i] == 0:
            sw = next(ii for ii in range(i + 1, 6) if A[ii][i] != 0)
            A[i], A[sw] = A[sw], A[i]; det_sign = -det_sign
        for ii in range(i + 1, 6):
            for jj in range(i + 1, 6):
                A[ii][jj] = (A[ii][jj] * A[i][i] - A[ii][i] * A[i][jj]) // prev
        prev = A[i][i]
    assert abs(det_sign * A[5][5]) == r
    norm1 = math.sqrt(sum(x * x for x in red[0]))
    return norm1, norm1 / r ** (1 / 6), red

def main():
    rng = random.Random(SEED)
    curves, violations = [], 0
    for idx, (p, b, r) in enumerate(CURVES):
        pts, order = canonical_points(p, b)
        assert order == r and is_prime(r), (p, order, r)
        P = pts[0]
        assert P[1] != 0
        dlog, cur = {}, None
        for k in range(1, r):
            cur = add(cur, P, p)
            assert cur is not None
            dlog[cur] = k
        assert add(cur, P, p) is None
        small = pts[:M]
        d = []
        for (x, y) in small:
            # canonical point may be -kP; dlog of canonical representative:
            d.append(dlog[(x, y)] if (x, y) in dlog else (-dlog[(x, p - y)]) % r)
        norm1, gamma, red = relation_gamma(d, r)
        gammas = []
        for _ in range(T):
            dt = rng.sample(range(1, r), M)
            gammas.append(relation_gamma(dt, r)[1])
        mu, sigma = statistics.fmean(gammas), statistics.stdev(gammas)
        z = (gamma - mu) / sigma
        curves.append({"curve": f"E{idx+1}", "p": p, "b": b, "r": r,
                       "generator": list(P),
                       "smallest_x_points": [list(q) for q in small],
                       "dlogs": d, "b1": red[0],
                       "b1_norm": round(norm1, 6), "gamma": round(gamma, 6),
                       "baseline_mu": round(mu, 6), "baseline_sigma": round(sigma, 6),
                       "baseline_gammas": [round(g, 6) for g in gammas],
                       "z": round(z, 4)})
    hits = sum(1 for c in curves if c["z"] <= -3.0)
    verdict = "CONFIRMED" if hits >= 3 else "REFUTED"
    out = {"task": "T-9683", "seed": SEED, "T": T, "m": M,
           "curves": curves, "curves_z_le_minus3": hits,
           "verdict": verdict, "violations": violations}
    print("ECDLP_RESULT_JSON " + json.dumps(out))
    print(json.dumps({"ok": True}))

if __name__ == "__main__":
    main()
