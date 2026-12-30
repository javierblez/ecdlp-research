#!/usr/bin/env python3
"""T-10382: Alpha sweep of interval vs random Semaev S_3 relations and F_r-rank.

Pure Python 3, deterministic, self-contained.  For six deterministic
prime-order curves E/F_p: y^2 = x^3 + x + b (p in {2003,3001,4001,5003,
6007,7001}), and alpha in {1.0,1.5,2.0}, the factor-base size is
k = floor(sqrt(alpha*r)).  We compare the interval factor base of the k
smallest x-coordinates with C=30 seeded random k-subsets.  All proper
unordered m=3 relations are enumerated exactly, checked for S_3=0 mod p
and M v = 0 mod r, and the exact rank_F_r(M) is computed.  Prints one
compact JSON object on the final stdout line.
"""
import json
import math
import random

CURVES_P = [2003, 3001, 4001, 5003, 6007, 7001]
ALPHAS = [1.0, 1.5, 2.0]
C = 30
SEED_BASE = 20261230
Z_CURVE_MAX = 3.0
Z_POOLED_MAX = 2.5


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
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod_prime(a, p):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    # Tonelli-Shanks for the (unlikely) p = 1 mod 4 cases.
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    x = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        x = x * b % p
        b2 = b * b % p
        t = t * b2 % p
        c = b2
        m = i
    return x


def count_curve_points(p, a, b):
    """Exact #E(F_p) by summing Legendre symbols over all x."""
    n = 1  # point at infinity
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        ls = legendre(rhs, p)
        if ls == 0:
            n += 1
        elif ls == 1:
            n += 2
    return n


def pick_b(p):
    b = 1
    while True:
        if (4 + 27 * b * b) % p != 0:
            r = count_curve_points(p, 1, b)
            if r != p and is_prime(r):
                return b, r
        b += 1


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
        lam = (3 * x1 * x1 + a) % p * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def point_of_order_table(p, a, b, r):
    """Return (G, x_of_t) where x_of_t[t] = x([t]G), t=0..r-1."""
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs != 0 and legendre(rhs, p) == 1:
            y = sqrt_mod_prime(rhs, p)
            G = (x, y)
            break
    assert G is not None
    assert (G[1] * G[1] - (G[0] ** 3 + a * G[0] + b)) % p == 0
    xs = [None] * r
    P = None
    for t in range(r):
        xs[t] = None if P is None else P[0]
        P = ec_add(P, G, p, a)
    assert P is None, "r*G != O"
    assert xs[0] is None
    # canonical representatives 1..(r-1)/2 are distinct x-coordinates
    half = (r - 1) // 2
    pos = {}
    reps = {}
    for t in range(1, r):
        canon = t if t <= r - t else r - t
        x = xs[t]
        assert xs[canon] == x or r - t == canon
        if canon in reps:
            assert reps[canon] == x
        else:
            reps[canon] = x
    assert len(reps) == half
    assert len(set(reps.values())) == half
    # Sort canonical indices by x-coordinate.
    ordered = sorted(range(1, half + 1), key=lambda t: reps[t])
    assert len(ordered) == half
    for idx, t in enumerate(ordered):
        pos[reps[t]] = (idx, t)
    return G, xs, ordered, pos, reps


def semaev_s3(xi, xj, xk, p, a, b):
    # S_3(x_i,x_j,x_k) = (x_i-x_j)^2 x_k^2
    #  - 2((x_i+x_j)(x_i x_j + a) + 2b) x_k
    #  + (x_i x_j - a)^2 - 4b(x_i+x_j)
    xij = xi * xj % p
    d = (xi - xj) % p
    t1 = d * d % p * (xk * xk % p) % p
    t2 = (2 * (((xi + xj) % p * ((xij + a) % p) + 2 * b) % p)) % p * xk % p
    t3 = ((xij - a) % p) ** 2 % p
    t4 = 4 * b % p * ((xi + xj) % p) % p
    return (t1 - t2 + t3 - t4) % p


def rank_mod_prime(rows, ncols, q):
    """Exact Gaussian elimination rank over F_q for prime q."""
    # Sparse dictionary incremental basis keyed by pivot column; initial rows
    # have only three nonzero entries, which keeps the elimination fast.
    basis = {}
    rank = 0
    for row in rows:
        v = {c: val % q for c, val in row.items() if val % q}
        while v:
            pivot = min(v)
            if pivot in basis:
                bv = basis[pivot]
                factor = v[pivot]
                # subtract factor * bv
                for c, bval in bv.items():
                    nv = (v.get(c, 0) - factor * bval) % q
                    if nv:
                        v[c] = nv
                    elif c in v:
                        del v[c]
                if pivot in v and v[pivot] % q == 0:
                    del v[pivot]
            else:
                inv = pow(v[pivot], q - 2, q)
                basis[pivot] = {c: (val * inv) % q for c, val in v.items()}
                rank += 1
                break
    return rank


def enumerate_relations(xs_sorted, ns, r):
    """Enumerate all proper unordered m=3 relations exactly.

    xs_sorted: factor-base x-coordinates sorted increasingly.
    ns: canonical discrete logs of the corresponding points (1..(r-1)/2).
    Returns list of (i,j,l,s,eps_l) and rows as sparse dicts.
    """
    k = len(xs_sorted)
    pos = {n: idx for idx, n in enumerate(ns)}
    rows = []
    triples = []
    for i in range(k):
        ni = ns[i]
        for j in range(i + 1, k):
            nj = ns[j]
            for s in (1, -1):
                t = (ni + s * nj) % r
                if t == 0:
                    continue
                canon = t if t <= r - t else r - t
                l = pos.get(canon)
                if l is None or l <= j:
                    continue
                nl = ns[l]
                eps = -1 if t == nl else 1
                row = {i: 1 % r, j: s % r, l: eps % r}
                # merge unlikely duplicate keys (i,j,l distinct)
                rows.append(row)
                triples.append((i, j, l, s, eps))
    return rows, triples


def analyze_base(xs_sorted, ns, p, a, b, r, do_brute=False):
    k = len(xs_sorted)
    rows, triples = enumerate_relations(xs_sorted, ns, r)
    s3_mismatch = 0
    kernel_violation = 0
    for (i, j, l, s, eps) in triples:
        if semaev_s3(xs_sorted[i], xs_sorted[j], xs_sorted[l], p, a, b) != 0:
            s3_mismatch += 1
        if (ns[i] + s * ns[j] + eps * ns[l]) % r != 0:
            kernel_violation += 1
    rank = rank_mod_prime(rows, k, r)
    R = len(rows)
    brute_ok = None
    if do_brute:
        # Independent O(k^3) Semaev cube-root scan.
        brute = []
        for i in range(k):
            xi = xs_sorted[i]
            for j in range(i + 1, k):
                xj = xs_sorted[j]
                for l in range(j + 1, k):
                    if semaev_s3(xi, xj, xs_sorted[l], p, a, b) == 0:
                        brute.append((i, j, l))
        enum_triples = sorted((i, j, l) for i, j, l, _, _ in triples)
        brute_ok = (len(brute) == R and sorted(brute) == enum_triples)
    return {
        "R": R,
        "rank": rank,
        "deficiency": R - rank,
        "s3_mismatch": s3_mismatch,
        "kernel_violation": kernel_violation,
        "rank_le_k_minus_1": rank <= k - 1,
        "brute_ok": brute_ok,
    }


def mean_sd(vals):
    m = sum(vals) / len(vals)
    if len(vals) > 1:
        var = sum((v - m) ** 2 for v in vals) / (len(vals) - 1)
        sd = math.sqrt(var)
    else:
        sd = 0.0
    return m, sd


def main():
    records = []
    curves_info = []
    all_ok = True
    for p in CURVES_P:
        a = 1
        b, r = pick_b(p)
        assert (4 + 27 * b * b) % p != 0
        assert is_prime(r) and r != p
        G, x_of_t, ordered, pos_by_x, reps = point_of_order_table(p, a, b, r)
        half = (r - 1) // 2
        # Full list of x-coordinates indexed in increasing x order.
        ordered_x = [reps[t] for t in ordered]
        ordered_n = ordered[:]
        curves_info.append({"p": p, "a": a, "b": b, "r": r, "half": half})

        for alpha in ALPHAS:
            k = int(math.floor(math.sqrt(alpha * r)))
            assert k <= half
            # Interval base: k smallest x-coordinates = first k in ordered_x.
            interval = (ordered_x[:k], ordered_n[:k])
            # 30 seeded random k-subsets of distinct x-coordinates.
            # Control seed convention: SEED_BASE + p (same as T-10380).
            rng = random.Random(SEED_BASE + p)
            controls = []
            for c in range(C):
                idxs = rng.sample(range(half), k)
                # Keep the factor base sorted by x-coordinate for enumeration.
                idxs.sort()
                xs_c = [ordered_x[idx] for idx in idxs]
                ns_c = [ordered_n[idx] for idx in idxs]
                controls.append((xs_c, ns_c))
            int_res = analyze_base(interval[0], interval[1], p, a, b, r,
                                   do_brute=True)
            ctrl_res = []
            for cidx, (xsc, nsc) in enumerate(controls):
                ctrl_res.append(analyze_base(xsc, nsc, p, a, b, r,
                                             do_brute=(cidx == 0)))
            R_ctrl = [z["R"] for z in ctrl_res]
            rank_ctrl = [z["rank"] for z in ctrl_res]
            def_ctrl = [z["deficiency"] for z in ctrl_res]
            mean_R, sd_R = mean_sd(R_ctrl)
            mean_rank, sd_rank = mean_sd(rank_ctrl)
            mean_def, sd_def = mean_sd(def_ctrl)
            z_R = (int_res["R"] - mean_R) / sd_R if sd_R > 0 else 0.0
            z_rank = (int_res["rank"] - mean_rank) / sd_rank if sd_rank > 0 else 0.0
            z_def = (int_res["deficiency"] - mean_def) / sd_def if sd_def > 0 else 0.0
            # Aggregate verification flags.
            loo_ok = True
            for z in [int_res] + ctrl_res:
                if z["s3_mismatch"] != 0 or z["kernel_violation"] != 0:
                    loo_ok = False
                if not z["rank_le_k_minus_1"]:
                    loo_ok = False
                if z["brute_ok"] is False:
                    loo_ok = False
            if not loo_ok:
                all_ok = False
            records.append({
                "p": p,
                "b": b,
                "r": r,
                "alpha": alpha,
                "k": k,
                "regime": "R<k" if int_res["R"] < k else ("R>k" if int_res["R"] > k else "R=k"),
                "interval": int_res,
                "ctrl_mean_R": mean_R,
                "ctrl_sd_R": sd_R,
                "ctrl_mean_rank": mean_rank,
                "ctrl_sd_rank": sd_rank,
                "ctrl_mean_deficiency": mean_def,
                "ctrl_sd_deficiency": sd_def,
                "z_R": z_R,
                "z_rank": z_rank,
                "z_deficiency": z_def,
                "control_R_values": R_ctrl,
                "control_rank_values": rank_ctrl,
                "control_deficiency_values": def_ctrl,
                "all_certificates_ok": loo_ok,
            })

    # Pooled Stouffer Z per alpha across the 6 curves.
    pooled = {}
    criteria = {}
    for alpha in ALPHAS:
        recs = [rec for rec in records if rec["alpha"] == alpha]
        Z_R = sum(rec["z_R"] for rec in recs) / math.sqrt(len(recs))
        Z_rank = sum(rec["z_rank"] for rec in recs) / math.sqrt(len(recs))
        Z_def = sum(rec["z_deficiency"] for rec in recs) / math.sqrt(len(recs))
        max_abs_z_R = max(abs(rec["z_R"]) for rec in recs)
        max_abs_z_rank = max(abs(rec["z_rank"]) for rec in recs)
        max_abs_z_def = max(abs(rec["z_deficiency"]) for rec in recs)
        per_curve_ok = (max_abs_z_R <= Z_CURVE_MAX and
                        max_abs_z_rank <= Z_CURVE_MAX)
        pooled_ok = (abs(Z_R) <= Z_POOLED_MAX and abs(Z_rank) <= Z_POOLED_MAX)
        pooled[str(alpha)] = {
            "Z_R": Z_R,
            "Z_rank": Z_rank,
            "Z_deficiency": Z_def,
            "max_abs_z_R": max_abs_z_R,
            "max_abs_z_rank": max_abs_z_rank,
            "max_abs_z_deficiency": max_abs_z_def,
        }
        criteria[str(alpha)] = {
            "per_curve_z_ok": per_curve_ok,
            "pooled_Z_ok": pooled_ok,
            "all_criteria_ok": bool(per_curve_ok and pooled_ok),
        }

    curves_verified = all(is_prime(c["r"]) and c["r"] != c["p"] for c in curves_info)
    integrity_ok = bool(curves_verified and all_ok)
    all_criterion_holds = all(
        criteria[str(a)]["all_criteria_ok"] for a in ALPHAS
    )
    result = {
        "task": "T-10382",
        "curves": curves_info,
        "records": [
            {key: rec[key] for key in (
                "p", "b", "r", "alpha", "k", "regime",
                "interval", "ctrl_mean_R", "ctrl_sd_R",
                "ctrl_mean_rank", "ctrl_sd_rank",
                "ctrl_mean_deficiency", "ctrl_sd_deficiency",
                "z_R", "z_rank", "z_deficiency",
                "all_certificates_ok")}
            for rec in records
        ],
        "control_distributions": [
            {key: rec[key] for key in (
                "p", "alpha", "control_R_values",
                "control_rank_values", "control_deficiency_values")}
            for rec in records
        ],
        "pooled": pooled,
        "criteria": criteria,
        "curves_verified": curves_verified,
        "all_certificates_ok": all_ok,
        "integrity_ok": integrity_ok,
        "all_criteria_ok": all_criterion_holds,
        "ok": integrity_ok,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
