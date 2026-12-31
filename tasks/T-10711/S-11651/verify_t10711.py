#!/usr/bin/env python3
"""
verify_t10711.py — Pure-stdlib exact census for T-10711.

Scope: ECDLP academic research (synthetic prime-field curves, 16-64 bit).
Tests whether bounded rational-slope (y/x) factor bases on prime-order E(F_p)
are statistically indistinguishable from random negation-closed factor bases
in Semaev S_3 relation density and F_r-rank, for
E_p : y^2 = x^3 + x + b_p, p in {1009, 1511, 2003, 2503, 3001, 4001},
b_p minimal >= 1 with r_p = |E_p(F_p)| an odd prime, r_p != p.

Clause (1): zero S3/kernel algebraic violations on the slope base and
all 240 matched random controls (C=40 per curve).
Clause (2): every per-curve |z_p(R)| <= 3.0 and |z_p(rho)| <= 3.0.
Clause (3): both Stouffer pooled scores |Z_pool| <= 2.5.

Determinism: per-curve PRNG seed = 20261230 + p (documented inline);
controls sample M_p negation pairs uniformly without replacement from
(E(F_p)\{O})/{+-} using random.Random(seed).sample.
Runs in well under 90 s on the server sandbox (pure Python, no C).
"""
import json
import math
import random
import sys
import time

PS = [1009, 1511, 2003, 2503, 3001, 4001]
A = 1  # curve y^2 = x^3 + A*x + b
C = 40  # controls per curve
BASE_SEED = 20261230
T0 = time.time()


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def legendre(a, p):
    v = pow(a % p, (p - 1) // 2, p)
    if v == p - 1:
        return -1
    return v  # 0 or 1


def curve_order(p, b):
    n = 1  # point at infinity
    for x in range(p):
        n += 1 + legendre(x * x * x + A * x + b, p)
    return n


def inv(a, p):
    return pow(a % p, p - 2, p)


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2:
        m = (3 * x1 * x1 + A) * inv(2 * y1, p) % p
    else:
        m = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, p):
    R = None
    cur = P
    while k:
        if k & 1:
            R = ec_add(R, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return R


def curve_points(p, b):
    sq = {}
    for y in range(p):
        sq[(y * y) % p] = y
    pts = []
    for x in range(p):
        rhs = (x * x * x + A * x + b) % p
        if rhs in sq:
            y = sq[rhs]
            pts.append((x, y))
            if y != 0:
                pts.append((x, (p - y) % p))
    return pts


def s3(x1, x2, x3, b, p):
    t1 = ((x1 - x2) ** 2 % p) * (x3 * x3 % p) % p
    t2 = 2 * (((x1 + x2) * ((x1 * x2 + 1) % p) + 2 * b) % p) * x3 % p
    t3 = (x1 * x2 - 1) ** 2 % p
    t4 = 4 * b * (x1 + x2) % p
    return (t1 - t2 + t3 - t4) % p


def dlog(Q, G, r, p):
    """k in [0, r) with Q = [k]G (BSGS, r small prime)."""
    m = math.isqrt(r) + 1
    table = {}
    cur = None
    for j in range(m):
        table[cur] = j
        cur = ec_add(cur, G, p)
    mG = ec_mul(m, G, p)
    mGn = ec_neg(mG, p)
    gamma = Q
    for i in range(m):
        if gamma in table:
            k = i * m + table[gamma]
            if k < r:
                return k
        gamma = ec_add(gamma, mGn, p)
    raise ValueError("dlog failed")


def neg_pairs(points, p):
    """Canonical negation pairs of E(F_p)\{O}: rep = point with y <= (p-1)/2."""
    half = (p - 1) // 2
    reps = sorted({P if P[1] <= half else ec_neg(P, p) for P in points if P is not None})
    return reps


def census(base, p, b, r, reps, pair_of, dlogs):
    """
    Exact S3 relation census R and F_r-rank rho of a negation-closed factor base.

    base: set of points (tuples). reps: canonical reps of all pairs in base.
    pair_of: point -> pair index. dlogs[k]: dlog of base reps relative to G=reps[0].
    Returns (R, rho, violations, rows).
    """
    B = sorted(base)
    M = len(reps)
    total = 0
    rows = []
    violations = 0
    for i1 in range(len(B)):
        P1 = B[i1]
        for i2 in range(i1 + 1, len(B)):
            P2 = B[i2]
            P3 = ec_neg(ec_add(P1, P2, p), p)
            if P3 not in base or P3 == P1 or P3 == P2:
                continue
            # distinct-point relation => all x distinct automatically
            x1, y1 = P1
            x2, y2 = P2
            x3, y3 = P3
            if x1 == x2 or x1 == x3 or x2 == x3:
                continue
            if s3(x1, x2, x3, b, p) != 0:
                violations += 1
            total += 1
            # one row per negation orbit: take this orientation; signs relative
            # to canonical reps of the three pairs
            row = [0] * M
            ok = True
            ssum = 0
            for P, sgn in ((P1, 1), (P2, 1), (P3, 1)):
                # express P = s * rep[pair]
                j = pair_of[P]
                rep = reps[j]
                if P == rep:
                    s = 1
                elif P == ec_neg(rep, p):
                    s = -1
                else:
                    ok = False
                    break
                row[j] = s
                ssum = (ssum + s * dlogs[j]) % r
            if not ok:
                violations += 1
                continue
            if ssum % r != 0:
                violations += 1
            rows.append(row)
    if total % 6 != 0:
        violations += 1  # bookkeeping invariant broken
    R = total // 6
    rho = gf_rank(rows, M, r) if rows else 0
    return R, rho, violations, rows


def gf_rank(rows, ncols, r):
    mat = [row[:] for row in rows]
    nrows = len(mat)
    rank = 0
    for col in range(ncols):
        piv = None
        for row in range(rank, nrows):
            if mat[row][col] % r != 0:
                piv = row
                break
        if piv is None:
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        invp = pow(mat[rank][col] % r, r - 2, r)
        for row in range(nrows):
            if row != rank and mat[row][col] % r != 0:
                f = (mat[row][col] * invp) % r
                for c in range(col, ncols):
                    mat[row][c] = (mat[row][c] - f * mat[rank][c]) % r
        rank += 1
        if rank == nrows:
            break
    return rank


def analyze_curve(p):
    out = {"p": p}
    # 1. certify curve: minimal b with odd prime order r != p
    b = 1
    while True:
        n = curve_order(p, b)
        if n % 2 == 1 and is_prime(n) and n != p:
            bp, rp = b, n
            break
        b += 1
    out["b_p"] = bp
    out["r_p"] = rp

    pts = curve_points(p, bp)
    assert len(pts) == rp - 1, (len(pts), rp)  # affine points; +infinity gives rp
    # every non-O point has order r (r prime); check [r]G = O for a generator
    G = pts[1] if pts[0] is None else pts[0]
    assert ec_mul(rp, G, p) is None

    reps_all = neg_pairs(pts, p)  # all negation pairs of the curve
    total_pairs = len(reps_all)
    assert total_pairs * 2 == rp - 1
    pair_of_all = {P: i for i, P in enumerate(reps_all)}

    # 2. minimal slope bound B_p with M_p = |B_u|/2 >= ceil(1.2 sqrt(r_p))
    target = math.ceil(1.2 * math.sqrt(rp))
    slope_vals = []
    for P in pts:
        if P is None or P[0] == 0:
            continue
        x, y = P
        u = (y * inv(x, p)) % p
        slope_vals.append(min(u, p - u))
    slope_vals.sort()
    Bp = None
    for B in range(0, (p - 1) // 2 + 1):
        # count points with min-slope <= B
        cnt = 0
        for v in slope_vals:
            if v <= B:
                cnt += 1
            else:
                break
        if cnt // 2 >= target:
            Bp = B
            break
    assert Bp is not None
    out["B_p"] = Bp

    base = {P for P in pts if P is not None and P[0] != 0
            and min((P[1] * inv(P[0], p)) % p,
                    p - (P[1] * inv(P[0], p)) % p) <= Bp}
    assert len(base) % 2 == 0
    M = len(base) // 2
    out["M_p"] = M
    assert M >= target, (M, target)

    # canonical reps of the slope base
    half = (p - 1) // 2
    reps = sorted({P if P[1] <= half else ec_neg(P, p) for P in base})
    assert len(reps) == M
    pair_of = {}
    for i, P in enumerate(reps):
        pair_of[P] = i
        pair_of[ec_neg(P, p)] = i
    assert len(pair_of) == 2 * M

    # dlog vector of canonical reps w.r.t. G0 = reps[0]
    G0 = reps[0]
    dlogs = [dlog(P, G0, rp, p) for P in reps]
    assert dlogs[0] == 1 % rp  # G0 = [1]G0

    R_u, rho_u, viol_u, rows_u = census(base, p, bp, rp, reps, pair_of, dlogs)
    out["R_u"] = R_u
    out["rho_u"] = rho_u
    out["violations_base"] = viol_u

    # 3. controls
    seed = BASE_SEED + p
    rng = random.Random(seed)
    all_reps = reps_all
    pair_index = {P: i for i, P in enumerate(all_reps)}
    Rs = []
    rhos = []
    viol_ctrl = 0
    for c in range(C):
        idx = rng.sample(range(total_pairs), M)
        ctrl = set()
        for i in idx:
            rep = all_reps[i]
            ctrl.add(rep)
            ctrl.add(ec_neg(rep, p))
        creps = sorted(all_reps[i] for i in idx)
        cpair = {}
        for j, P in enumerate(creps):
            cpair[P] = j
            cpair[ec_neg(P, p)] = j
        assert len(cpair) == 2 * M
        cdlogs = [dlog(P, creps[0], rp, p) for P in creps]
        Rc, rhoc, violc, _ = census(ctrl, p, bp, rp, creps, cpair, cdlogs)
        viol_ctrl += violc
        Rs.append(Rc)
        rhos.append(rhoc)

    mu_R = sum(Rs) / C
    mu_rho = sum(rhos) / C
    sd_R = math.sqrt(sum((x - mu_R) ** 2 for x in Rs) / (C - 1))
    sd_rho = math.sqrt(sum((x - mu_rho) ** 2 for x in rhos) / (C - 1))
    z_R = (R_u - mu_R) / sd_R if sd_R > 0 else 0.0
    z_rho = (rho_u - mu_rho) / sd_rho if sd_rho > 0 else 0.0
    out["controls_seed"] = seed
    out["mu_R"] = mu_R
    out["mu_rho"] = mu_rho
    out["sd_R"] = sd_R
    out["sd_rho"] = sd_rho
    out["z_R"] = z_R
    out["z_rho"] = z_rho
    out["ctrl_violations"] = viol_ctrl
    out["elapsed_s"] = round(time.time() - T0, 3)
    return out


def main():
    results = []
    total_violations = 0
    for p in PS:
        r = analyze_curve(p)
        results.append(r)
        total_violations += r["violations_base"] + r["ctrl_violations"]

    clause1 = total_violations == 0
    clause2 = all(abs(r["z_R"]) <= 3.0 and abs(r["z_rho"]) <= 3.0 for r in results)
    Zpool_R = sum(r["z_R"] for r in results) / math.sqrt(6)
    Zpool_rho = sum(r["z_rho"] for r in results) / math.sqrt(6)
    clause3 = abs(Zpool_R) <= 2.5 and abs(Zpool_rho) <= 2.5
    outcome = "supports" if (clause1 and clause2 and clause3) else "refutes"

    final = {
        "ok": True,
        "task": "T-10711",
        "curves": results,
        "clause1_zero_violations": clause1,
        "clause2_z_bounds": clause2,
        "clause3_pooled": clause3,
        "Z_pool_R": Zpool_R,
        "Z_pool_rho": Zpool_rho,
        "total_violations": total_violations,
        "outcome": outcome,
        "elapsed_s": round(time.time() - T0, 3),
    }
    print(json.dumps(final, indent=2))
    # Compact machine-readable result line for the harness reproduce check.
    print("ECDLP_RESULT_JSON: " + json.dumps(final))


if __name__ == "__main__":
    main()
