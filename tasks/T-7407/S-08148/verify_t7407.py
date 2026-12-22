#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-7407 (C3-F5Target.3).

Deterministic 6 prime-order j=0 curves (p == 1 mod 3, 16-18 bit, seed 828706),
certified by Cornacchia/traces plus [r]P = O.  For each curve:
  * build B=20 C3-orbit factor base F_u (20 nonzero orbits u=x^3, 60 x-coords,
    120 signed points);
  * collect exact 4-summand target decompositions P1+P2+P3+P4=R over 150
    deterministic targets R=[c]P via signed pair-sum MITM (four distinct
    x-coordinates, exact EC closure verified on every hit);
  * map each signed term +/-phi^e(Q_j) to coefficient +/-lambda^e on orbit
    column j in F_r, assemble sparse rows A f = c, and solve over F_r by
    exact incremental Gaussian elimination;
  * decompose a fresh Q=[k]P, compute k_rec = sum coeff*f mod r and check
    k_rec == k and [k_rec]P == Q.

Prints one compact JSON object with ECDLP_RESULT_JSON prefix.
"""

import json
import math
import random
import time

SEED = 828706
B = 20
N_CURVES = 6
N_TARGETS = 150


def is_prime(n: int) -> bool:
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


def sqrt_mod(a: int, p: int):
    """Tonelli-Shanks square root mod odd prime p; None for non-residue."""
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 1, t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


def ec_add(P, Q, p: int, b: int):
    """Affine addition on y^2 = x^3 + b; None is O."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = 3 * x1 * x1 % p * pow(2 * y1 % p, -1, p) % p
    else:
        m = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    return (x3, (m * (x1 - x3) - y1) % p)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k: int, P, p: int, b: int):
    if k < 0:
        return ec_neg(ec_mul(-k, P, p, b), p)
    R, Q = None, P
    while k:
        if k & 1:
            R = ec_add(R, Q, p, b)
        Q = ec_add(Q, Q, p, b)
        k >>= 1
    return R


def on_curve(P, p: int, b: int) -> bool:
    return P is None or (P[1] * P[1] - (P[0] ** 3 + b)) % p == 0


def distinct_prime_factors(n: int):
    fs, d, t = [], 2, n
    while d * d <= t:
        if t % d == 0:
            fs.append(d)
            while t % d == 0:
                t //= d
        d += 1
    if t > 1:
        fs.append(t)
    return fs


def primitive_root(p: int) -> int:
    fs = distinct_prime_factors(p - 1)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fs):
            return g
    raise RuntimeError("no primitive root")


def sqrt_pm3(p: int) -> int:
    a = p - 3
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 1, t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


def cornacchia_3(p: int, r: int):
    r0, r1 = p, r
    lim = math.isqrt(p)
    while r1 > lim:
        r0, r1 = r1, r0 % r1
    rem = p - r1 * r1
    if rem % 3:
        return None
    y2 = rem // 3
    y = math.isqrt(y2)
    return (r1, y) if y * y == y2 else None


def ab_representation(p: int):
    r = sqrt_pm3(p)
    sol = cornacchia_3(p, r) or cornacchia_3(p, p - r)
    a, b = sol
    if b % 3 == 0:
        Bv = 2 * (b // 3)
        A0 = 2 * a
    else:
        s = 1 if (a + b) % 3 == 0 else -1
        Bv = (a + s * b) // 3
        A0 = a - 3 * s * b
    A = A0 if A0 % 3 == 1 else -A0
    assert A * A + 27 * Bv * Bv == 4 * p
    return A, Bv


def cornacchia_traces(p: int):
    A, Bv = ab_representation(p)
    t1 = (A + 9 * Bv) // 2
    t2 = (A - 9 * Bv) // 2
    return [A, -A, t1, -t1, t2, -t2], A, Bv


def bsgs_log(P, Q, p: int, b: int, r: int) -> int:
    if Q is None:
        return 0
    m = math.isqrt(r) + 1
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = ec_add(cur, P, p, b)
    step = ec_neg(ec_mul(m, P, p, b), p)
    gamma = Q
    for i in range(m + 1):
        if gamma in table:
            return (i * m + table[gamma]) % r
        gamma = ec_add(gamma, step, p, b)
    raise RuntimeError("dlog failed")


def gen_curves():
    rng = random.Random(SEED)
    curves = []
    bit_schedule = [16, 17, 18, 16, 17, 18]
    for idx in range(N_CURVES):
        bits = bit_schedule[idx]
        while True:
            p = rng.randrange(1 << (bits - 1), 1 << bits)
            if p % 3 != 1 or not is_prime(p):
                continue
            traces, A, Bv = cornacchia_traces(p)
            cand = sorted({p + 1 - t for t in traces
                           if p + 1 - t != p and p + 1 - t > 3 and is_prime(p + 1 - t)},
                          reverse=True)
            if not cand:
                continue
            g = primitive_root(p)
            found = None
            for k in range(6):
                b = pow(g, k, p)
                P = None
                for x in range(1, p):
                    y = sqrt_mod((x * x % p * x + b) % p, p)
                    if y:
                        P = (x, y)
                        break
                if P is None:
                    continue
                for N in cand:
                    if ec_mul(N, P, p, b) is None:
                        found = (b, N, P)
                        break
                if found:
                    break
            if found is None:
                continue
            b, r, P = found
            # Certify: r is one of the Cornacchia/trace orders, r prime,
            # P != O on E_b, and [r]P = O => #E_b = r.
            assert r in [p + 1 - t for t in traces] and is_prime(r) and r != p
            assert on_curve(P, p, b) and ec_mul(r, P, p, b) is None
            omega = pow(g, (p - 1) // 3, p)
            assert omega != 1 and pow(omega, 3, p) == 1
            phiP = ((omega * P[0]) % p, P[1])
            assert on_curve(phiP, p, b)
            lam = bsgs_log(P, phiP, p, b, r)
            assert 0 < lam < r and ec_mul(lam, P, p, b) == phiP
            assert (lam * lam + lam + 1) % r == 0
            curves.append({"idx": idx, "bits": bits, "p": p, "b": b, "r": r,
                           "P": P, "g": g, "omega": omega, "lambda": lam,
                           "A": A, "B": Bv, "traces": sorted(p + 1 - t for t in traces)})
            break
    return curves


def build_factor_base(curve):
    p, b, omega = curve["p"], curve["b"], curve["omega"]
    cubes = {}
    for x in range(1, p):
        u = pow(x, 3, p)
        cubes.setdefault(u, []).append(x)
    orbits = []
    for u in sorted(cubes):
        if len(orbits) >= B:
            break
        rhs = (u + b) % p
        if rhs == 0:
            continue
        y0 = sqrt_mod(rhs, p)
        if y0 is None:
            continue
        roots = sorted(cubes[u])
        assert len(roots) == 3  # p == 1 mod 3, u nonzero cube
        x0 = roots[0]
        emap = {}
        w = 1
        for e in range(3):
            emap[x0 * w % p] = e
            w = w * omega % p
        assert set(emap) == set(roots)
        if y0 > p - y0:
            y0 = p - y0
        orbits.append({"u": u, "x0": x0, "y0": y0, "roots": roots, "emap": emap})
    assert len(orbits) == B
    xs = []
    for j, o in enumerate(orbits):
        for x in o["roots"]:
            xs.append((x, j, o["emap"][x], o["y0"]))
    xs.sort()
    assert len(xs) == 3 * B and len({z[0] for z in xs}) == 3 * B
    return orbits, xs


def build_pair_map(xs, p: int, b: int):
    N = len(xs)
    pm = {}
    pts = [(z[0], z[3]) for z in xs]
    for i in range(N):
        xi, yi = pts[i]
        for k in range(i + 1, N):
            xk, yk = pts[k]
            for si in (-1, 1):
                Pi = (xi, si * yi % p)
                for sk in (-1, 1):
                    Pk = (xk, sk * yk % p)
                    S = ec_add(Pi, Pk, p, b)
                    pm.setdefault(S, []).append((i, si, k, sk))
    return pm


def batch_complements(keys, R, p: int, b: int):
    XR, YR = R
    n = len(keys)
    ds = [0] * n
    pref = [1] * n
    acc = 1
    for idx, (X, Y) in enumerate(keys):
        d = (XR - X) % p
        if d == 0:
            ds[idx] = None
            pref[idx] = acc
        else:
            ds[idx] = d
            acc = acc * d % p
            pref[idx] = acc
    inv = pow(acc, p - 2, p)
    invs = [0] * n
    for idx in range(n - 1, -1, -1):
        if ds[idx] is None:
            continue
        prev = pref[idx - 1] if idx > 0 else 1
        invs[idx] = inv * prev % p
        inv = inv * ds[idx] % p
    T = [None] * n
    for idx, (X, Y) in enumerate(keys):
        if ds[idx] is None:
            T[idx] = ec_add(R, (X, (-Y) % p), p, b)
        else:
            m = (Y + YR) % p * invs[idx] % p
            Tx = (m * m - XR - X) % p
            Ty = (m * (XR - Tx) - YR) % p
            T[idx] = (Tx, Ty)
    return T


def find_decompositions(R, p: int, b: int, xs, pm, keys=None):
    if keys is None:
        keys = list(pm.keys())
    keypos = {pt: i for i, pt in enumerate(keys)}
    T = batch_complements(keys, R, p, b)
    seen = set()
    for idx, S in enumerate(keys):
        Tj = T[idx]
        jdx = keypos.get(Tj)
        if jdx is None or jdx < idx:
            continue
        for i1, s1, i2, s2 in pm[S]:
            for i3, s3, i4, s4 in pm[Tj]:
                if i1 == i3 or i1 == i4 or i2 == i3 or i2 == i4:
                    continue
                seen.add(tuple(sorted(((i1, s1), (i2, s2), (i3, s3), (i4, s4)))))
    return seen


def gauss_add(basis, vec, rhs, r: int):
    """Add one equation to incremental row-echelon basis over F_r.
    Returns True if row was consistent, False if it produced 0 = nonzero."""
    row = [v % r for v in vec] + [rhs % r]
    for piv in sorted(basis):
        fac = row[piv]
        if fac:
            brow = basis[piv]
            row = [(row[k] - fac * brow[k]) % r for k in range(B + 1)]
    pivot = None
    for k in range(B):
        if row[k]:
            pivot = k
            break
    if pivot is None:
        return row[B] == 0
    inv = pow(row[pivot], -1, r)
    row = [x * inv % r for x in row]
    basis[pivot] = row
    return True


def gauss_solve(basis, r: int):
    if len(basis) < B:
        return None
    f = [0] * B
    for piv in sorted(basis, reverse=True):
        brow = basis[piv]
        val = brow[B]
        for k in range(piv + 1, B):
            if brow[k]:
                val -= brow[k] * f[k]
        f[piv] = val % r
    return f


def run_curve(curve):
    p, b, r, P, lam = curve["p"], curve["b"], curve["r"], curve["P"], curve["lambda"]
    orbits, xs = build_factor_base(curve)
    pm = build_pair_map(xs, p, b)
    keys = list(pm.keys())
    # True logarithms of the orbit representatives, used only to audit equations.
    true_logs = [bsgs_log(P, (o["x0"], o["y0"]), p, b, r) for o in orbits]
    # Validate orbit representatives and basis coefficients directly.
    lam_pow = [1, lam, lam * lam % r]
    xinfo = {i: (xs[i][1], xs[i][2]) for i in range(3 * B)}
    for j, o in enumerate(orbits):
        assert on_curve((o["x0"], o["y0"]), p, b)
        assert ec_mul(true_logs[j], P, p, b) == (o["x0"], o["y0"])
        for e in range(3):
            assert ec_mul(true_logs[j] * lam_pow[e] % r, P, p, b) == (o["roots"][0] * pow(curve["omega"], e, p) % p, o["y0"])
    rng = random.Random(SEED * 100 + curve["idx"])
    target_cs = []
    seen_c = set()
    while len(target_cs) < N_TARGETS:
        c = rng.randrange(1, r)
        if c not in seen_c:
            seen_c.add(c)
            target_cs.append(c)
    basis = {}
    row_count = 0
    inconsistent = 0
    failed_relations = 0
    total_hits = 0
    for c in target_cs:
        R = ec_mul(c, P, p, b)
        hits = find_decompositions(R, p, b, xs, pm, keys)
        total_hits += len(hits)
        for hit in hits:
            # Exact EC closure check: sum of the four signed points equals R.
            S = None
            row = [0] * B
            for i, s in hit:
                x, j, e, y0 = xs[i]
                pt = (x, s * y0 % p)
                S = pt if S is None else ec_add(S, pt, p, b)
                coeff = s * lam_pow[e] % r
                row[j] = (row[j] + coeff) % r
            ok_curve = (S == R)
            lhs = sum(row[j] * true_logs[j] for j in range(B)) % r
            ok_linear = (lhs == c)
            if not (ok_curve and ok_linear):
                failed_relations += 1
            row_count += 1
            if not gauss_add(basis, row, c, r):
                inconsistent += 1
    rank = len(basis)
    sol = gauss_solve(basis, r)
    consistent = (rank == B and inconsistent == 0)
    sol_matches = (sol == true_logs) if sol is not None else False

    # Fresh target Q=[k]P, exact 4-summand F_u decomposition, scalar recovery.
    rng2 = random.Random(SEED * 1000 + curve["idx"])
    attempts = 0
    fresh = None
    while attempts < 50:
        attempts += 1
        k = rng2.randrange(1, r)
        if k in seen_c:
            continue
        Q = ec_mul(k, P, p, b)
        hitsQ = find_decompositions(Q, p, b, xs, pm, keys)
        if hitsQ:
            hit = min(hitsQ)
            S = None
            row = [0] * B
            for i, s in hit:
                x, j, e, y0 = xs[i]
                pt = (x, s * y0 % p)
                S = pt if S is None else ec_add(S, pt, p, b)
                row[j] = (row[j] + s * lam_pow[e]) % r
            if S == Q:
                k_rec = sum(row[j] * sol[j] for j in range(B)) % r if sol is not None else None
                rec_ok = (sol is not None and k_rec == k and ec_mul(k_rec, P, p, b) == Q)
                fresh = {"attempts": attempts, "k": k, "k_rec": k_rec,
                         "decomposition": [list(t) for t in hit],
                         "exact_point": S == Q, "recovered": rec_ok}
            break
    if fresh is None:
        fresh = {"attempts": attempts, "k": None, "k_rec": None,
                 "decomposition": None, "exact_point": False, "recovered": False}
    rec_ok = bool(fresh["recovered"])
    return {
        "idx": curve["idx"], "bits": curve["bits"], "p": p, "b": b, "r": r,
        "P": list(P), "omega": curve["omega"], "lambda": lam,
        "trace_candidates": curve["traces"],
        "factor_base_orbits": B, "factor_base_xcoords": 3 * B,
        "pair_map_keys": len(pm), "pair_map_entries": sum(len(v) for v in pm.values()),
        "targets": N_TARGETS, "total_hits": total_hits,
        "rows": row_count, "rank": rank, "inconsistent_rows": inconsistent,
        "consistent": consistent, "solution_matches_true_logs": sol_matches,
        "failed_relations": failed_relations,
        "fresh_attempts": fresh["attempts"], "fresh_k": fresh["k"],
        "fresh_k_rec": fresh["k_rec"], "fresh_exact_point": fresh["exact_point"],
        "fresh_recovered": rec_ok,
    }


def main():
    t0 = time.time()
    curves = gen_curves()
    assert len(curves) == N_CURVES
    results = []
    for c in curves:
        results.append(run_curve(c))
    full_consistent = sum(1 for x in results if x["consistent"])
    rec_success = sum(1 for x in results if x["fresh_recovered"])
    rank_lt = sum(1 for x in results if x["rank"] < B)
    failed_total = sum(x["failed_relations"] for x in results)
    supports = (full_consistent >= 5 and rec_success >= 5 and failed_total == 0)
    refutes = (rank_lt >= 2 or rec_success < 5)
    if supports:
        verdict = "supports"
    elif refutes:
        verdict = "refutes"
    else:
        verdict = "inconclusive"
    out = {
        "ok": True,
        "task": "T-7407",
        "seed": SEED,
        "curves": N_CURVES,
        "B": B,
        "factor_base_xcoords": 3 * B,
        "targets_per_curve": N_TARGETS,
        "curves_data": results,
        "full_rank_consistent_curves": full_consistent,
        "fresh_recovered_curves": rec_success,
        "rank_lt_B_curves": rank_lt,
        "failed_relations_total": failed_total,
        "verdict": verdict,
        "outcome": verdict,
        "no_sub_sqrt_claim": True,
        "elapsed_s": round(time.time() - t0, 3),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
