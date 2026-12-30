#!/usr/bin/env python3
"""Verification experiment for T-10380.

Critical-window Semaev S_3 relation-matrix F_r-rank pseudorandomness for
interval factor bases on 8 deterministic prime-order curves E/F_p:
y^2 = x^3 + x + b.

Pure Python 3, deterministic, self-contained.  Prints a compact JSON object on
the final stdout line.
"""
import json
import math
import random
import sys

CURVES_P = [1009, 1511, 2003, 2503, 3001, 3511, 4001, 5003]
C = 30
SEED_BASE = 20261230
Z_CURVE_MAX = 3.0
Z_POOLED_MAX = 2.5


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


def legendre(n: int, p: int) -> int:
    n %= p
    if n == 0:
        return 0
    v = pow(n, (p - 1) // 2, p)
    return 1 if v == 1 else -1


def sqrt_mod_p(n: int, p: int):
    """Tonelli-Shanks square root modulo odd prime p; None if non-residue."""
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    c = pow(z, q, p)
    x = pow(n, (q + 1) // 2, p)
    t = pow(n, q, p)
    m = s
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
            if i >= m:
                raise RuntimeError("Tonelli-Shanks failure")
        b = pow(c, 1 << (m - i - 1), p)
        x = x * b % p
        bb = b * b % p
        t = t * bb % p
        c = bb
        m = i
    return x


def count_points(p: int, a: int, b: int) -> int:
    cnt = 1  # point at infinity
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif legendre(rhs, p) == 1:
            cnt += 2
    return cnt


def ec_add(P, Q, p: int, a: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        num = (3 * x1 * x1 + a) % p
        den = (2 * y1) % p
        if den == 0:
            return None
        lam = num * pow(den, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def select_b(p: int):
    b = 1
    while True:
        if (4 + 27 * b * b) % p != 0:
            r = count_points(p, 1, b)
            if r != p and is_prime(r):
                return b, r
        b += 1


def semaev_s3(xi: int, xj: int, xl: int, p: int, a: int, b: int) -> int:
    # S_3(x_i,x_j,x_l) =
    # (xi-xj)^2 xl^2 - 2((xi+xj)(xi*xj+a)+2b) xl + (xi*xj-a)^2 - 4b(xi+xj)
    xi_xj = xi * xj % p
    term1 = (xi - xj) % p
    term1 = term1 * term1 % p * (xl * xl % p) % p
    mid = ((xi + xj) % p * ((xi_xj + a) % p) + 2 * b) % p
    term2 = 2 * mid % p * xl % p
    term3 = (xi_xj - a) % p
    term3 = term3 * term3 % p
    term4 = 4 * b % p * ((xi + xj) % p) % p
    return (term1 - term2 + term3 - term4) % p


def rank_mod_p(rows, k: int, p: int) -> int:
    """Exact Gaussian elimination rank over F_p (p prime)."""
    mat = [row[:] for row in rows]
    rank = 0
    nrows = len(mat)
    for col in range(k):
        pivot = None
        for r in range(rank, nrows):
            if mat[r][col] % p != 0:
                pivot = r
                break
        if pivot is None:
            continue
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        inv = pow(mat[rank][col], p - 2, p)
        prow = mat[rank]
        # normalize pivot row
        for c in range(col, k):
            prow[c] = prow[c] * inv % p
        for r in range(nrows):
            if r != rank:
                factor = mat[r][col] % p
                if factor:
                    rr = mat[r]
                    for c in range(col, k):
                        rr[c] = (rr[c] - factor * prow[c]) % p
        rank += 1
        if rank == k:
            break
    return rank


def enumerate_relations(xs, ns, xcoord, r):
    """Exact enumeration of proper unordered m=3 relations.

    Factor-base points are P_i = [n_i] G with canonical 1 <= n_i <= (r-1)/2
    and distinct x_i = x(P_i), sorted by increasing x_i.  A triple i<j<l has
    S_3(x_i,x_j,x_l)=0 in F_p iff there is s in {+1,-1} with
    n_i + s*n_j = eps*n_l (mod r), eps in {+1,-1}.  Equivalently n_i+s*n_j
    has x-coordinate x_l.  We test each pair i<j for l>j so every unordered
    triple is counted exactly once (via its two smallest x-indices).
    Row: (1 at i, s at j, eps_l at l), satisfying row . n = 0 mod r.
    """
    k = len(xs)
    pos = {n: idx for idx, n in enumerate(ns)}
    rows = []
    signed_triples = []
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
                # t == nl  => ni+s*nj - nl == 0 => eps_l = -1
                # t == -nl => ni+s*nj + nl == 0 => eps_l = +1
                eps_l = -1 if t == nl else 1
                row = [0] * k
                row[i] = 1
                row[j] = s % r
                row[l] = eps_l % r
                rows.append(row)
                signed_triples.append((i, j, l, s, eps_l))
    return rows, signed_triples


def brute_s3_relations(xs, p, a, b):
    """Independent O(k^3) Semaev S_3 count over all unordered triples."""
    k = len(xs)
    found = []
    for i in range(k):
        xi = xs[i]
        for j in range(i + 1, k):
            xj = xs[j]
            for l in range(j + 1, k):
                if semaev_s3(xi, xj, xs[l], p, a, b) == 0:
                    found.append((i, j, l))
    return found


def analyze_base(xs, ns, p, a, b, r, xcoord, full_s3_check=False):
    k = len(xs)
    rows, triples = enumerate_relations(xs, ns, xcoord, r)
    # Certificate checks on detected relations
    s3_mismatch = 0
    kernel_violation = 0
    for (i, j, l, s, eps_l) in triples:
        if semaev_s3(xs[i], xs[j], xs[l], p, a, b) % p != 0:
            s3_mismatch += 1
        if (ns[i] + s * ns[j] + eps_l * ns[l]) % r != 0:
            kernel_violation += 1
    rank = rank_mod_p(rows, k, p=r)
    # NOTE: field is F_r; pass p=r (r is prime).
    R = len(rows)
    if full_s3_check:
        brute = brute_s3_relations(xs, p, a, b)
        if len(brute) != R:
            raise RuntimeError(
                f"S3 brute count {len(brute)} != enumerated R {R}"
            )
        # verify same triples exactly
        if sorted((i, j, l) for i, j, l, _, _ in triples) != sorted(brute):
            raise RuntimeError("S3 brute triple set differs from enumeration")
    return {
        "R": R,
        "rank": rank,
        "s3_mismatch": s3_mismatch,
        "kernel_violation": kernel_violation,
        "rank_le_k_minus_1": rank <= k - 1,
    }


def main():
    per_curve = []
    all_clause1 = True
    for idx, p in enumerate(CURVES_P):
        a = 1
        b, r = select_b(p)
        disc = (4 + 27 * b * b) % p
        assert disc != 0
        assert is_prime(r) and r != p

        # Find a nonzero point G on E (prime order r => any nonzero point
        # generates E(F_p)).
        G = None
        for x in range(p):
            rhs = (x * x % p * x + a * x + b) % p
            if rhs != 0 and legendre(rhs, p) == 1:
                y = sqrt_mod_p(rhs, p)
                G = (x, y)
                break
        assert G is not None
        assert (G[1] * G[1] - (G[0] ** 3 + a * G[0] + b)) % p == 0

        # Exact group table via multiples of G: xcoord[t] = x([t]G)
        xcoord = [None] * r
        T = None
        for t in range(1, r):
            T = ec_add(T, G, p, a)
            assert T is not None
            xcoord[t] = T[0]
        T = ec_add(T, G, p, a)
        assert T is None  # r*G = O
        # Verify x symmetry and distinct canonical half
        half = (r - 1) // 2
        for t in range(1, half + 1):
            assert xcoord[t] == xcoord[r - t]
        assert len(set(xcoord[1:half + 1])) == half
        # Verify the half-table exhausts all affine x-coordinates on E
        n_x_affine = 0
        for x in range(p):
            rhs = (x * x % p * x + a * x + b) % p
            if rhs == 0 or legendre(rhs, p) == 1:
                n_x_affine += 1
        assert half == n_x_affine == (r - 1) // 2

        k = math.isqrt(3 * r // 2)
        # entries: all distinct x-coordinates with representative dlog
        # n in 1..(r-1)/2 corresponding to P=[n]G.
        entries = [(xcoord[t], t) for t in range(1, half + 1)]
        entries.sort(key=lambda z: z[0])
        assert len(entries) == half
        assert len(set(x for x, _ in entries)) == half

        # Interval factor base: k smallest x-coordinates
        int_entries = entries[:k]
        xs_int = [x for x, _ in int_entries]
        ns_int = [n for _, n in int_entries]
        int_res = analyze_base(
            xs_int, ns_int, p, a, b, r, xcoord, full_s3_check=True
        )

        # 30 seeded random k-subsets of distinct x-coordinates
        rng = random.Random(SEED_BASE + p)
        ctrl_R = []
        ctrl_rank = []
        ctrl_s3_mismatch = 0
        ctrl_kernel_violation = 0
        ctrl_rank_ok = True
        for c in range(C):
            chosen_idx = sorted(rng.sample(range(half), k))
            chosen = [entries[t] for t in chosen_idx]
            chosen.sort(key=lambda z: z[0])
            xs = [x for x, _ in chosen]
            ns = [n for _, n in chosen]
            res = analyze_base(xs, ns, p, a, b, r, xcoord, full_s3_check=(c == 0))
            ctrl_R.append(res["R"])
            ctrl_rank.append(res["rank"])
            ctrl_s3_mismatch += res["s3_mismatch"]
            ctrl_kernel_violation += res["kernel_violation"]
            if not res["rank_le_k_minus_1"]:
                ctrl_rank_ok = False

        def sample_mean_sd(vals):
            m = sum(vals) / len(vals)
            var = sum((v - m) ** 2 for v in vals) / (len(vals) - 1)
            return m, math.sqrt(var)

        mean_R, sd_R = sample_mean_sd(ctrl_R)
        mean_rank, sd_rank = sample_mean_sd(ctrl_rank)
        if sd_R == 0:
            raise RuntimeError("zero control sd for R")
        if sd_rank == 0:
            raise RuntimeError("zero control sd for rank")
        z_R = (int_res["R"] - mean_R) / sd_R
        z_rank = (int_res["rank"] - mean_rank) / sd_rank

        clause1_ok = (
            int_res["s3_mismatch"] == 0
            and int_res["kernel_violation"] == 0
            and int_res["rank_le_k_minus_1"]
            and ctrl_s3_mismatch == 0
            and ctrl_kernel_violation == 0
            and ctrl_rank_ok
        )
        all_clause1 = all_clause1 and clause1_ok

        rec = {
            "p": p,
            "a": a,
            "b": b,
            "r": r,
            "k": k,
            "half_x_count": half,
            "interval": {
                "R": int_res["R"],
                "rank": int_res["rank"],
                "s3_mismatch": int_res["s3_mismatch"],
                "kernel_violation": int_res["kernel_violation"],
                "rank_le_k_minus_1": int_res["rank_le_k_minus_1"],
            },
            "controls": {
                "C": C,
                "seed": SEED_BASE + p,
                "mean_R": mean_R,
                "sd_R": sd_R,
                "mean_rank": mean_rank,
                "sd_rank": sd_rank,
                "min_R": min(ctrl_R),
                "max_R": max(ctrl_R),
                "min_rank": min(ctrl_rank),
                "max_rank": max(ctrl_rank),
                "s3_mismatch_total": ctrl_s3_mismatch,
                "kernel_violation_total": ctrl_kernel_violation,
                "rank_le_k_minus_1_all": ctrl_rank_ok,
                "control_R": ctrl_R,
                "control_rank": ctrl_rank,
            },
            "z_R": z_R,
            "z_rank": z_rank,
            "clause1_ok": clause1_ok,
            "clause2_R_ok": abs(z_R) <= Z_CURVE_MAX,
            "clause2_rank_ok": abs(z_rank) <= Z_CURVE_MAX,
        }
        per_curve.append(rec)

    Z_R = sum(rec["z_R"] for rec in per_curve) / math.sqrt(len(per_curve))
    Z_rank = sum(rec["z_rank"] for rec in per_curve) / math.sqrt(len(per_curve))
    clause2_ok = all(
        rec["clause2_R_ok"] and rec["clause2_rank_ok"] for rec in per_curve
    )
    clause3_ok = abs(Z_R) <= Z_POOLED_MAX and abs(Z_rank) <= Z_POOLED_MAX
    hypothesis_supported = bool(all_clause1 and clause2_ok and clause3_ok)

    out = {
        "ok": True,
        "task": "T-10380",
        "curves": len(per_curve),
        "C": C,
        "seed_base": SEED_BASE,
        "clause1_ok": all_clause1,
        "clause2_ok": clause2_ok,
        "clause3_ok": clause3_ok,
        "Z_R": Z_R,
        "Z_rank": Z_rank,
        "hypothesis_supported": hypothesis_supported,
        "per_curve": per_curve,
    }
    print(json.dumps(out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
