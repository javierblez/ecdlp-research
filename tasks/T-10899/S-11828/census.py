"""T-10899: Origin-slope (y/x mod p) factor-base S3/F_r-rank census.

Verifies curves, builds minimal-B origin-slope factor bases, enumerates exact
S3 relations split into ray-collinear vs non-ray, computes F_r ranks, compares
against 40 seeded random negation-symmetric controls per curve, and returns a
supports/refutes verdict against the pooled Z-score thresholds.
"""

import math
import random
import json

# ---- curve data: (p, b, r) ----
CURVES = [
    (1009, 14, 1013),
    (1201, 26, 1153),
    (1409, 3, 1453),
    (1601, 48, 1553),
    (1801, 17, 1759),
    (2003, 20, 2083),
]
A = 1
K_CONTROLS = 40

def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True

def inv(a, p):
    return pow(a % p, p - 2, p)

def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)

def affine_points(p, a, b):
    sq = {}
    for y in range(p):
        sq.setdefault((y * y) % p, []).append(y)
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs in sq:
            for y in sq[rhs]:
                pts.append((x, y))
    return pts

def bal(u, p):
    u = u % p
    return min(u, p - u)

def slope(P, p):
    x, y = P
    return (y * inv(x, p)) % p

def build_factor_base(pts, p, b, r):
    """Minimal B with |F| >= 2*ceil(sqrt(r)), x != 0."""
    threshold = 2 * math.ceil(math.sqrt(r))
    # group points by bal(slope)
    bybal = {}
    for P in pts:
        x, y = P
        if x == 0:
            continue
        s = slope(P, p)
        bybal.setdefault(bal(s, p), []).append(P)
    # find minimal B
    B = None
    F = []
    for cand in range(1, p):
        F = [Q for bb in range(0, cand + 1) for Q in bybal.get(bb, [])]
        if len(F) >= threshold:
            B = cand
            break
    assert B is not None, "could not reach threshold"
    return B, F, threshold

def enumerate_relations(F, p, a):
    """Return list of relation triples (each a tuple of 3 points, sorted) with
    P1+P2+P3 == O, distinct points. Use pair approach for O(M^2)."""
    index = {P: i for i, P in enumerate(F)}
    Fset = set(F)
    relations = set()
    n = len(F)
    for i in range(n):
        P1 = F[i]
        for j in range(i + 1, n):
            P2 = F[j]
            # Q = -(P1+P2)
            s12 = ec_add(P1, P2, p, a)
            if s12 is None:
                continue
            P3 = ec_neg(s12, p)
            if P3 is None or P3 not in Fset:
                continue
            k = index[P3]
            if k == i or k == j:
                continue
            # count each unordered triple once: require k > j
            if k > j:
                relations.add((P1, P2, P3))
    return [tuple(sorted(t, key=lambda P: (P[0], P[1]))) for t in relations]

def semaev_s3(x1, x2, x3, p, a, b):
    """Semaev S3 via the squared collinearity condition; ==0 mod p iff the
    x-coordinates can belong to three curve points summing to O (necessary)."""
    x1 %= p; x2 %= p; x3 %= p
    A = (x1 * x1 * x1 + a * x1 + b) % p
    B = (x2 * x2 * x2 + a * x2 + b) % p
    # x3 = x(P1+P2) = lambda^2 - x1 - x2  =>  x3+x1+x2 = (y2-y1)^2/(x2-x1)^2
    C = ((x1 + x2 + x3) % p) * ((x2 - x1) % p) % p * ((x2 - x1) % p) % p
    return ((A + B - C) ** 2 - 4 * A * B) % p

def negation_pairs(F, p):
    """Return dict rep -> list of points in pair, rep = point with y < p/2."""
    pairs = {}
    for P in F:
        x, y = P
        rep = P if y < p / 2 else ec_neg(P, p)
        pairs.setdefault(rep, []).append(P)
    return pairs

def rank_over_fr(matrix, r):
    """Gaussian elimination rank of a list-of-rows matrix over F_r.
    matrix: list of lists of ints (entries mod r). Returns rank."""
    if not matrix:
        return 0
    nrows = len(matrix)
    ncols = len(matrix[0])
    M = [[v % r for v in row] for row in matrix]
    rank = 0
    col = 0
    while col < ncols and rank < nrows:
        # find pivot
        piv = None
        for row in range(rank, nrows):
            if M[row][col] % r != 0:
                piv = row
                break
        if piv is None:
            col += 1
            continue
        M[rank], M[piv] = M[piv], M[rank]
        invp = inv(M[rank][col], r)
        for row in range(nrows):
            if row != rank and M[row][col] % r != 0:
                f = (M[row][col] * invp) % r
                for c in range(col, ncols):
                    M[row][c] = (M[row][c] - f * M[rank][c]) % r
        rank += 1
        col += 1
    return rank

def relation_matrix(relations, reps, p, r):
    """Build signed incidence matrix: rows = reps (sorted), cols = relations."""
    rep_index = {rep: i for i, rep in enumerate(reps)}
    # sign of a point within its pair: +1 if point is rep, -1 otherwise
    def sign_of(P):
        x, y = P
        rep = P if y < p / 2 else ec_neg(P, p)
        return +1 if P == rep else -1, rep
    ncols = len(relations)
    nrows = len(reps)
    mat = [[0] * ncols for _ in range(nrows)]
    for j, rel in enumerate(relations):
        for P in rel:
            sgn, rep = sign_of(P)
            mat[rep_index[rep]][j] = (mat[rep_index[rep]][j] + sgn) % r
    return mat

def analyze_curve(p, b, r, seed):
    pts = affine_points(p, A, b)
    B, F, threshold = build_factor_base(pts, p, b, r)
    # negation symmetry check
    Fset = set(F)
    sym = all(ec_neg(P, p) in Fset for P in F)
    m = len(F) // 2
    relations = enumerate_relations(F, p, A)
    # S3 cross-check on all relations
    s3_ok = all(semaev_s3(P[0][0], P[1][0], P[2][0], p, A, b) == 0 for P in relations)
    # group-law re-verification
    gl_ok = all(ec_add(ec_add(P[0], P[1], p, A), P[2], p, A) is None for P in relations)
    slopes = {P: slope(P, p) for P in F}
    R_ray = sum(1 for rel in relations if slopes[rel[0]] == slopes[rel[1]] == slopes[rel[2]])
    R_tot = len(relations)
    R_nonray = R_tot - R_ray
    # ranks
    pairs = negation_pairs(F, p)
    reps = sorted(pairs.keys(), key=lambda P: (P[0], P[1]))
    mat_tot = relation_matrix(relations, reps, p, r)
    rk_tot = rank_over_fr(mat_tot, r)
    nonray_rels = [rel for rel in relations if not (slopes[rel[0]] == slopes[rel[1]] == slopes[rel[2]])]
    mat_nonray = relation_matrix(nonray_rels, reps, p, r)
    rk_nonray = rank_over_fr(mat_nonray, r)
    # controls
    rng = random.Random(seed)
    all_pairs = negation_pairs([P for P in pts if P[0] != 0], p)
    all_reps = list(all_pairs.keys())
    ctrl_R_tot = []
    ctrl_R_nonray = []
    ctrl_rk_tot = []
    ctrl_rk_nonray = []
    ctrl_violations = 0
    for c in range(K_CONTROLS):
        chosen = rng.sample(all_reps, m)
        ctrl = []
        for rep in chosen:
            ctrl.append(rep)
            ctrl.append(ec_neg(rep, p))
        crels = enumerate_relations(ctrl, p, A)
        # violation check
        for rel in crels:
            if semaev_s3(rel[0][0], rel[1][0], rel[2][0], p, A, b) != 0:
                ctrl_violations += 1
            if ec_add(ec_add(rel[0], rel[1], p, A), rel[2], p, A) is not None:
                ctrl_violations += 1
        cs = {P: slope(P, p) for P in ctrl}
        c_ray = sum(1 for rel in crels if cs[rel[0]] == cs[rel[1]] == cs[rel[2]])
        c_tot = len(crels)
        c_nonray = c_tot - c_ray
        ctrl_R_tot.append(c_tot)
        ctrl_R_nonray.append(c_nonray)
        cpairs = negation_pairs(ctrl, p)
        creps = sorted(cpairs.keys(), key=lambda P: (P[0], P[1]))
        cmat_tot = relation_matrix(crels, creps, p, r)
        ctrl_rk_tot.append(rank_over_fr(cmat_tot, r))
        cnonray = [rel for rel in crels if not (cs[rel[0]] == cs[rel[1]] == cs[rel[2]])]
        cmat_nonray = relation_matrix(cnonray, creps, p, r)
        ctrl_rk_nonray.append(rank_over_fr(cmat_nonray, r))
    return {
        "p": p, "b": b, "r": r, "B": B, "M": len(F), "threshold": threshold,
        "m": m, "negation_symmetric": sym,
        "R_tot": R_tot, "R_ray": R_ray, "R_nonray": R_nonray,
        "s3_ok": s3_ok, "group_law_ok": gl_ok,
        "rk_tot": rk_tot, "rk_nonray": rk_nonray, "nreps": len(reps),
        "ctrl_R_tot": ctrl_R_tot, "ctrl_R_nonray": ctrl_R_nonray,
        "ctrl_rk_tot": ctrl_rk_tot, "ctrl_rk_nonray": ctrl_rk_nonray,
        "ctrl_violations": ctrl_violations,
    }

def mean(xs):
    return sum(xs) / len(xs)

def pstd(xs):
    mu = mean(xs)
    return math.sqrt(sum((x - mu) ** 2 for x in xs) / len(xs))

def sstd(xs):
    if len(xs) < 2:
        return 0.0
    mu = mean(xs)
    return math.sqrt(sum((x - mu) ** 2 for x in xs) / (len(xs) - 1))

def zscore(obs, ctrl):
    mu = mean(ctrl)
    sd = pstd(ctrl)
    if sd == 0:
        return 0.0 if obs == mu else float("inf")
    return (obs - mu) / sd

def pooled(zs):
    return sum(zs) / math.sqrt(len(zs))

def main():
    results = []
    for idx, (p, b, r) in enumerate(CURVES):
        res = analyze_curve(p, b, r, seed=20261230 + p)
        results.append(res)

    print("=" * 70)
    print("T-10899 ORIGIN-SLOPE FACTOR-BASE CENSUS (per-curve results)")
    print("=" * 70)
    for res in results:
        print(f"\np={res['p']} b={res['b']} r={res['r']}")
        print(f"  B={res['B']}  M={res['M']}  threshold={res['threshold']}  "
              f"m={res['m']}  negation_symmetric={res['negation_symmetric']}")
        print(f"  R_tot={res['R_tot']}  R_ray={res['R_ray']}  R_nonray={res['R_nonray']}")
        print(f"  S3_ok={res['s3_ok']}  group_law_ok={res['group_law_ok']}  "
              f"ctrl_violations={res['ctrl_violations']}")
        print(f"  rk_tot={res['rk_tot']}  rk_nonray={res['rk_nonray']}  nreps={res['nreps']}")
        print(f"  ctrl R_tot: mean={mean(res['ctrl_R_tot']):.3f} pstd={pstd(res['ctrl_R_tot']):.3f}")
        print(f"  ctrl R_nonray: mean={mean(res['ctrl_R_nonray']):.3f}")
        print(f"  ctrl rk_tot: mean={mean(res['ctrl_rk_tot']):.3f}")
        print(f"  ctrl rk_nonray: mean={mean(res['ctrl_rk_nonray']):.3f}")

    # z-scores and pooled
    Zs = {}
    for key in ["R_tot", "R_nonray", "rk_tot", "rk_nonray"]:
        zs = []
        for res in results:
            obs = res[key]
            ckey = "ctrl_" + key
            zs.append(zscore(obs, res[ckey]))
        Zs[key] = zs

    print("\n" + "=" * 70)
    print("Z-SCORES (per curve) AND POOLED Z")
    print("=" * 70)
    for key, zs in Zs.items():
        print(f"{key}: z per curve = " + ", ".join(f"{z:+.4f}" for z in zs)
              + f"   Z_pool = {pooled(zs):+.4f}")

    # thresholds
    z_Rtot = [zscore(res["R_tot"], res["ctrl_R_tot"]) for res in results]
    z_Rnon = [zscore(res["R_nonray"], res["ctrl_R_nonray"]) for res in results]
    z_rktot = [zscore(res["rk_tot"], res["ctrl_rk_tot"]) for res in results]
    z_rknon = [zscore(res["rk_nonray"], res["ctrl_rk_nonray"]) for res in results]

    clause1 = pooled(z_Rtot) > 3.0
    clause2 = (max(abs(z) for z in z_Rnon) <= 3.0) and (abs(pooled(z_Rnon)) <= 2.5)
    clause3 = (pooled(z_rktot) > 2.5) and (abs(pooled(z_rknon)) <= 2.5)
    verdict = "supports" if (clause1 and clause2 and clause3) else "refutes"

    print("\n" + "=" * 70)
    print("VERDICT AGAINST THRESHOLDS")
    print("=" * 70)
    print(f"Clause (1) Z_pool(R_tot) > 3.0 : {pooled(z_Rtot):+.4f} -> {clause1}")
    print(f"Clause (2) max|z(R_nonray)|<=3.0: {max(abs(z) for z in z_Rnon):+.4f} -> "
          f"{max(abs(z) for z in z_Rnon) <= 3.0}")
    print(f"Clause (2) |Z_pool(R_nonray)|<=2.5: {pooled(z_Rnon):+.4f} -> "
          f"{abs(pooled(z_Rnon)) <= 2.5}")
    print(f"Clause (3) Z_pool(rk_tot) > 2.5 : {pooled(z_rktot):+.4f} -> {pooled(z_rktot) > 2.5}")
    print(f"Clause (3) |Z_pool(rk_nonray)|<=2.5: {pooled(z_rknon):+.4f} -> "
          f"{abs(pooled(z_rknon)) <= 2.5}")
    print(f"\nOUTCOME: {verdict}")

    with open("results.json", "w") as f:
        json.dump({"results": results, "z": {
            "R_tot": z_Rtot, "R_nonray": z_Rnon, "rk_tot": z_rktot, "rk_nonray": z_rknon
        }, "Z_pool": {
            "R_tot": pooled(z_Rtot), "R_nonray": pooled(z_Rnon),
            "rk_tot": pooled(z_rktot), "rk_nonray": pooled(z_rknon)
        }, "verdict": verdict}, f, indent=2)
    print("\nSaved results.json")

if __name__ == "__main__":
    main()
