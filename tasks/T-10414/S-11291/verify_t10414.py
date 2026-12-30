#!/usr/bin/env python3
"""Verification experiment for T-10414.

Interval Semaev S_3 excess at alpha=2.0 on larger prime-order curves
E/F_p : y^2 = x^3 + x + b, p in {8009, 10007, 12007, 15013, 20011, 30011}.

For each p choose the smallest b >= 1 with 4 + 27*b^2 != 0 (mod p) and
r = |E(F_p)| prime with r != p.  At alpha = 2.0 set k = floor(sqrt(2*r)),
use the k smallest x-coordinates as the interval factor base, and compare
against C = 60 seeded random k-subsets with seed 20261230 + p.  Enumerate
exact proper unordered m=3 Semaev S_3 relations by canonical discrete-log
pair hashing, verify S_3 = 0 and kernel Mv = 0 for every relation, and
compute the exact rank of the sparse relation matrix M over F_r.

Pure Python 3, deterministic, self-contained.  Prints a compact JSON object
on the final stdout line.
"""
import json
import math
import random
import sys

CURVES_P = [8009, 10007, 12007, 15013, 20011, 30011]
C = 60
SEED_BASE = 20261230
Z_CURVE_MAX = 3.0
Z_POOLED_MAX = 2.5


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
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
    # (xi-xj)^2 xl^2 - 2((xi+xj)(xi*xj+a)+2b) xl
    #   + (xi*xj-a)^2 - 4b(xi+xj)
    xi_xj = xi * xj % p
    term1 = (xi - xj) % p
    term1 = term1 * term1 % p * (xl * xl % p) % p
    mid = ((xi + xj) % p * ((xi_xj + a) % p) + 2 * b) % p
    term2 = 2 * mid % p * xl % p
    term3 = (xi_xj - a) % p
    term3 = term3 * term3 % p
    term4 = 4 * b % p * ((xi + xj) % p) % p
    return (term1 - term2 + term3 - term4) % p


def rank_sparse(rows, k: int, r: int) -> int:
    """Exact rank over F_r of a sparse matrix given as lists of (col, val).

    Incremental row-echelon with modular normalization at each new pivot.
    """
    basis = {}
    rank = 0
    for entries in rows:
        v = dict(entries)
        while v:
            col = min(v)
            b = basis.get(col)
            if b is None:
                inv = pow(v[col], r - 2, r)
                basis[col] = {c: (val * inv) % r for c, val in v.items()}
                rank += 1
                break
            f = v[col]
            for c, bv in b.items():
                nv = (v.get(c, 0) - f * bv) % r
                if nv:
                    v[c] = nv
                else:
                    v.pop(c, None)
        if rank == k:
            break
    return rank


def rank_dense(rows, k: int, r: int) -> int:
    """Reference dense Gaussian elimination over F_r (for small checks)."""
    mat = [[0] * k for _ in range(len(rows))]
    for idx, entries in enumerate(rows):
        for c, val in entries:
            mat[idx][c] = val % r
    rank = 0
    nrows = len(mat)
    for col in range(k):
        pivot = None
        for rr in range(rank, nrows):
            if mat[rr][col] % r != 0:
                pivot = rr
                break
        if pivot is None:
            continue
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        inv = pow(mat[rank][col], r - 2, r)
        prow = mat[rank]
        for c in range(col, k):
            prow[c] = prow[c] * inv % r
        for rr in range(rank + 1, nrows):
            f = mat[rr][col] % r
            if f:
                rw = mat[rr]
                for c in range(col, k):
                    rw[c] = (rw[c] - f * prow[c]) % r
        rank += 1
        if rank == k:
            break
    return rank


def enumerate_relations(ns, r):
    """Exact enumeration of proper unordered m=3 relations.

    Factor-base points are P_i = [n_i] G with canonical 1 <= n_i <= (r-1)/2
    and distinct x_i = x(P_i), sorted by increasing x_i.  A triple i<j<l has
    S_3(x_i,x_j,x_l)=0 in F_p iff there is s in {+1,-1} and eps in {+1,-1}
    with n_i + s*n_j + eps*n_l = 0 (mod r).  We test each pair i<j for each
    sign s and require l>j, so every unordered triple relation is counted
    exactly once via its two smallest x-indices.

    Row entries: (i, 1), (j, s mod r), (l, eps mod r).
    """
    k = len(ns)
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
                # t == nl  => ni + s*nj - nl == 0 => eps = -1
                # t == -nl => ni + s*nj + nl == 0 => eps = +1
                eps = -1 if t == nl else 1
                rows.append(((i, 1), (j, s % r), (l, eps % r)))
                signed_triples.append((i, j, l, s, eps))
    return rows, signed_triples


def analyze_base(xs, ns, p, a, b, r, dense_check=False):
    k = len(xs)
    rows, triples = enumerate_relations(ns, r)
    s3_mismatch = 0
    kernel_violation = 0
    for (i, j, l, s, eps) in triples:
        if semaev_s3(xs[i], xs[j], xs[l], p, a, b) % p != 0:
            s3_mismatch += 1
        if (ns[i] + s * ns[j] + eps * ns[l]) % r != 0:
            kernel_violation += 1
    rank = rank_sparse(rows, k, r)
    if dense_check:
        rank_ref = rank_dense(rows, k, r)
        if rank_ref != rank:
            raise RuntimeError(
                f"sparse rank {rank} != dense rank {rank_ref}"
            )
    return {
        "R": len(rows),
        "rank": rank,
        "s3_mismatch": s3_mismatch,
        "kernel_violation": kernel_violation,
        "rank_le_k_minus_1": rank <= k - 1,
    }


def main():
    per_curve = []
    all_certificates_ok = True
    dense_verified = False
    for p in CURVES_P:
        a = 1
        b, r = select_b(p)
        disc = (4 + 27 * b * b) % p
        assert disc != 0
        assert is_prime(r) and r != p

        # Find a nonzero point G on E (prime order r => G generates E(F_p)).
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
        half = (r - 1) // 2
        for t in range(1, half + 1):
            assert xcoord[t] == xcoord[r - t]
        assert len(set(xcoord[1:half + 1])) == half
        n_x_affine = 0
        for x in range(p):
            rhs = (x * x % p * x + a * x + b) % p
            if rhs == 0 or legendre(rhs, p) == 1:
                n_x_affine += 1
        assert half == n_x_affine == (r - 1) // 2

        k = math.isqrt(2 * r)
        entries = [(xcoord[t], t) for t in range(1, half + 1)]
        entries.sort(key=lambda z: z[0])
        assert len(entries) == half
        assert len(set(x for x, _ in entries)) == half

        # Interval factor base: k smallest x-coordinates
        int_entries = entries[:k]
        xs_int = [x for x, _ in int_entries]
        ns_int = [n for _, n in int_entries]
        int_res = analyze_base(
            xs_int, ns_int, p, a, b, r, dense_check=not dense_verified
        )
        dense_verified = True

        # C = 60 seeded random k-subsets of distinct x-coordinates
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
            res = analyze_base(xs, ns, p, a, b, r)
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

        cert_ok = (
            int_res["s3_mismatch"] == 0
            and int_res["kernel_violation"] == 0
            and int_res["rank_le_k_minus_1"]
            and ctrl_s3_mismatch == 0
            and ctrl_kernel_violation == 0
            and ctrl_rank_ok
        )
        all_certificates_ok = all_certificates_ok and cert_ok
        positive_R = int_res["R"] > mean_R

        per_curve.append({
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
            },
            "z_R": z_R,
            "z_rank": z_rank,
            "positive_R_excess": positive_R,
            "certificates_ok": cert_ok,
        })

    n_curves = len(per_curve)
    Z_R = sum(rec["z_R"] for rec in per_curve) / math.sqrt(n_curves)
    Z_rank = sum(rec["z_rank"] for rec in per_curve) / math.sqrt(n_curves)
    positive_count = sum(1 for rec in per_curve if rec["positive_R_excess"])
    hypothesis_supported = bool(
        all_certificates_ok
        and Z_R > Z_POOLED_MAX
        and positive_count >= 4
    )
    out = {
        "ok": True,
        "task": "T-10414",
        "alpha": 2.0,
        "curves": n_curves,
        "C": C,
        "seed_base": SEED_BASE,
        "all_certificates_ok": all_certificates_ok,
        "positive_R_count": positive_count,
        "Z_R": Z_R,
        "Z_rank": Z_rank,
        "hypothesis_supported": hypothesis_supported,
        "per_curve": per_curve,
    }
    print(json.dumps(out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
