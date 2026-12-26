#!/usr/bin/env python3
"""
T-9626: Compare 3-sum meet-in-the-middle relation yields and F_r-rank growth
for interval vs. random negation-closed factor bases on prime-order E/F_p.

Pure-stdlib Python 3. Verifies the four prime-order curve orders, builds the
interval and random factor bases, runs exact O(M^2) meet-in-the-middle
3-sum decomposition (every found relation re-verified on the curve), measures
the 3-sum hit rate over N=1000 deterministic targets, collects K+5 relations,
and computes the exact F_r rank of the relation matrix by Gaussian elimination.
"""
import json
import math
import random

O = None  # point at infinity

curves = [
    {"p": 4001, "a": 1, "b": 27, "r": 4019, "label": "E1"},
    {"p": 8009, "a": 1, "b": 77, "r": 7919, "label": "E2"},
    {"p": 12007, "a": 1, "b": 28, "r": 12043, "label": "E3"},
    {"p": 16001, "a": 1, "b": 26, "r": 15859, "label": "E4"},
]

N_TARGETS = 1000
SEED = 9626
RANDOM_SEEDS = [1001, 1002, 1003, 1004, 1005]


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


def inv_mod(x, p):
    return pow(x % p, p - 2, p)


def ec_add(P, Q, a, p):
    if P is O:
        return Q
    if Q is O:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return O
        m = ((3 * x1 * x1 + a) % p) * inv_mod(2 * y1, p) % p
    else:
        m = ((y2 - y1) % p) * inv_mod((x2 - x1) % p, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is O:
        return O
    return (P[0], (-P[1]) % p)


def ec_mul(k, P, a, p):
    R = O
    QQ = P
    while k > 0:
        if k & 1:
            R = ec_add(R, QQ, a, p)
        QQ = ec_add(QQ, QQ, a, p)
        k >>= 1
    return R


def curve_points(p, a, b):
    squares = {}
    for y in range(p):
        squares.setdefault((y * y) % p, []).append(y)
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        ys = squares.get(rhs)
        if ys:
            for y in ys:
                pts.append((x, y))
    return pts


def find_generator(p, a, b, r):
    for P in curve_points(p, a, b):
        if P is O:
            continue
        if ec_mul(r, P, a, p) is O:
            return P
    raise RuntimeError("no generator found")


def rank_mod(rows, ncols, mod):
    mat = []
    for row in rows:
        rvec = [0] * ncols
        for c, v in row.items():
            rvec[c] = v % mod
        mat.append(rvec)
    rank = 0
    used = [False] * len(mat)
    for col in range(ncols):
        piv = -1
        for i in range(len(mat)):
            if not used[i] and mat[i][col] % mod != 0:
                piv = i
                break
        if piv == -1:
            continue
        used[piv] = True
        inv = inv_mod(mat[piv][col], mod)
        for c in range(col, ncols):
            mat[piv][c] = (mat[piv][c] * inv) % mod
        for i in range(len(mat)):
            if i != piv and mat[i][col] % mod != 0:
                factor = mat[i][col] % mod
                for c in range(col, ncols):
                    mat[i][c] = (mat[i][c] - factor * mat[piv][c]) % mod
        rank += 1
    return rank


def compute_K(r):
    K = math.floor(1.5 * (r ** (1.0 / 3.0)))
    while 8 * (K + 1) ** 3 <= 27 * r:
        K += 1
    while 8 * K ** 3 > 27 * r:
        K -= 1
    return K


def run_curve(c):
    p, a, b, r = c["p"], c["a"], c["b"], c["r"]
    label = c["label"]

    assert is_prime(r), f"{label}: r={r} is not prime"
    assert abs(p + 1 - r) <= 2 * math.isqrt(p) + 2, f"{label}: Hasse bound violated"
    G = find_generator(p, a, b, r)
    assert G is not O and ec_mul(r, G, a, p) is O, f"{label}: [r]G != O"
    Q = ec_mul(7, G, a, p)  # Q = [7]G in <P>

    K = compute_K(r)
    M = 2 * K

    pts = curve_points(p, a, b)
    valid_x = sorted({x for (x, y) in pts if x >= 1})
    assert len(valid_x) >= K, f"{label}: only {len(valid_x)} valid x < K={K}"

    # Map each valid x to a representative point (x, y).
    rep_of_x = {}
    for (x, y) in pts:
        if x >= 1 and x not in rep_of_x:
            rep_of_x[x] = (x, y)

    int_xs = valid_x[:K]

    def build_base(xs):
        F = []
        info = {}  # point -> (xidx, sign)
        for xidx, x in enumerate(xs):
            P = rep_of_x[x]
            F.append(P)
            info[P] = (xidx, +1)
            Np = ec_neg(P, p)
            F.append(Np)
            info[Np] = (xidx, -1)
        return F, info

    F_int, info_int = build_base(int_xs)

    # Deterministic targets (same for all bases on this curve -> fair comparison).
    rng_t = random.Random(SEED)
    targets = []
    tseen = set()
    while len(targets) < N_TARGETS:
        t = rng_t.randrange(1, r)
        R = ec_mul(t, G, a, p)
        if R is O or R in tseen:
            continue
        tseen.add(R)
        targets.append(R)

    # Deterministic relation targets.
    rng_r = random.Random(SEED + 1)
    rel_targets = []
    rseen = set()
    while len(rel_targets) < K + 5:
        ta = rng_r.randrange(1, r)
        tb = rng_r.randrange(1, r)
        R = ec_add(ec_mul(ta, G, a, p), ec_mul(tb, Q, a, p), a, p)
        if R is O or R in rseen:
            continue
        rseen.add(R)
        rel_targets.append(R)

    def decompose_all(F, info):
        # MITM pair-sum table: sum -> (P1, P2)
        pair_table = {}
        n = len(F)
        for i in range(n):
            Pi = F[i]
            for j in range(i, n):
                s = ec_add(Pi, F[j], a, p)
                if s not in pair_table:
                    pair_table[s] = (Pi, F[j])

        hits = 0
        for R in targets:
            found = None
            for P3 in F:
                RmP3 = ec_add(R, ec_neg(P3, p), a, p)
                if RmP3 in pair_table:
                    found = (pair_table[RmP3][0], pair_table[RmP3][1], P3)
                    break
            if found is not None:
                hits += 1
                s = ec_add(ec_add(found[0], found[1], a, p), found[2], a, p)
                assert s == R, f"{label}: relation verification failed (hit)"

        rows = []
        for R in rel_targets:
            found = None
            for P3 in F:
                RmP3 = ec_add(R, ec_neg(P3, p), a, p)
                if RmP3 in pair_table:
                    found = (pair_table[RmP3][0], pair_table[RmP3][1], P3)
                    break
            if found is None:
                continue
            P1, P2, P3 = found
            s = ec_add(ec_add(P1, P2, a, p), P3, a, p)
            assert s == R, f"{label}: relation verification failed (rank)"
            row = {}
            for Pt in (P1, P2, P3):
                xidx, sign = info[Pt]
                row[xidx] = (row.get(xidx, 0) + sign) % r
            rows.append(row)

        hit_rate = hits / N_TARGETS
        rank_val = rank_mod(rows, K, r) if rows else 0
        return {
            "pair_table_entries": len(pair_table),
            "targets": N_TARGETS,
            "hits": hits,
            "hit_rate": hit_rate,
            "relations_collected": len(rows),
            "rank": rank_val,
            "ncols": K,
            "full_rank": rank_val == K,
        }

    res_int = decompose_all(F_int, info_int)

    res_rand_list = []
    for seed in RANDOM_SEEDS:
        rng = random.Random(seed)
        xs = rng.sample(valid_x, K)
        F_rand, info_rand = build_base(xs)
        res_rand_list.append(decompose_all(F_rand, info_rand))

    return {
        "curve": label,
        "p": p, "a": a, "b": b, "r": r,
        "K": K, "M": M,
        "num_valid_x": len(valid_x),
        "interval": res_int,
        "random": res_rand_list,
    }


def main():
    all_results = []
    for c in curves:
        res = run_curve(c)
        all_results.append(res)
        print(json.dumps(res))

    print("\n=== VERDICT ===")
    overall_ok = True
    for res in all_results:
        ir = res["interval"]["hit_rate"]
        rates = [rr["hit_rate"] for rr in res["random"]]
        rand_avg = sum(rates) / len(rates)
        rand_min = min(rates)
        rand_max = max(rates)
        within15 = all(abs(ir - rr_) <= 0.15 for rr_ in rates)
        all_full = res["interval"]["full_rank"] and all(rr["full_rank"] for rr in res["random"])
        hyp = within15 and all_full
        if not hyp:
            overall_ok = False
        print(f"{res['curve']} (p={res['p']}, r={res['r']}, K={res['K']}, M={res['M']}):")
        print(f"  interval hit_rate={ir:.4f} rank={res['interval']['rank']}/{res['K']} full={res['interval']['full_rank']}")
        print(f"  rand   hit_rates={[round(x, 4) for x in rates]} avg={rand_avg:.4f} min={rand_min:.4f} max={rand_max:.4f}")
        print(f"  rand   ranks={[rr['rank'] for rr in res['random']]} full={[rr['full_rank'] for rr in res['random']]}")
        print(f"  within15%={within15} all_full_rank={all_full} -> HYPOTHESIS {'SUPPORTED' if hyp else 'NOT SUPPORTED'}")

    print(json.dumps({"ok": True, "hypothesis_supported": overall_ok}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
