#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9090:
Exact LLL (delta = 0.99) vs. 2-tour BKZ-6 with exact 6-D Schnorr-Euchner
SVP enumeration on 20 seeded 20-dimensional q-ary lattices (q=65537, k=10).

Lattice: for random A (10 x 10) mod q, basis rows [I_10 | A] and
[0 | q I_10], det = q^10, det^(1/20)=sqrt(q).

Methods:
  - exact integer LLL (Cohen Algorithm 2.6.7, delta=99/100) with exact
    Fraction Gram-Schmidt certification;
  - 2-tour BKZ block size 6: at each block j..min(j+5,19), form the
    exact projected Gram matrix from the full Fraction Gram-Schmidt
    decomposition, compute block Gram-Schmidt, run exact Schnorr-Euchner
    SVP enumeration with exact rational integer bounds, and if a strictly
    shorter projected vector is found, complete its primitive coefficient
    vector to a unimodular matrix, apply it to the block (preserving the
    lattice), and run exact LLL cleanup.

Reports ||b1||, delta_0=(||b1|| / q^(1/2))^(1/20), strict norm-reduction
count and verdict.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite lattice experiment only; no ECDLP/security claim.
"""
from fractions import Fraction
import json
import math
import random
import sys
import time

SEED = 9090
Q = 65537
D = 20
K = 10
N_LATTICES = 20
DELTA_NUM = 99
DELTA_DEN = 100
BLOCK_SIZE = 6
TOURS = 2


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def nearest_int_div(num, den):
    return (2 * num + den) // (2 * den)


def integer_lll(basis):
    d = len(basis)
    B = [row[:] for row in basis]
    D_arr = [1] * (d + 1)
    lam = [[0] * d for _ in range(d)]

    def incremental_gs(k):
        for j in range(k + 1):
            u = dot(B[k], B[j])
            for i in range(j):
                u = (D_arr[i + 1] * u - lam[k][i] * lam[j][i]) // D_arr[i]
            if j < k:
                lam[k][j] = u
            else:
                D_arr[k + 1] = u

    def red(k, l):
        if 2 * abs(lam[k][l]) <= D_arr[l + 1]:
            return
        q_int = nearest_int_div(lam[k][l], D_arr[l + 1])
        bk = B[k]
        bl = B[l]
        for idx in range(d):
            bk[idx] -= q_int * bl[idx]
        lam[k][l] -= q_int * D_arr[l + 1]
        for i in range(l):
            lam[k][i] -= q_int * lam[l][i]

    def swap_rows(k):
        B[k], B[k - 1] = B[k - 1], B[k]
        for j in range(k - 1):
            lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
        lam_kk1 = lam[k][k - 1]
        b_new = (D_arr[k - 1] * D_arr[k + 1] +
                 lam_kk1 * lam_kk1) // D_arr[k]
        for i in range(k + 1, k_max + 1):
            t = lam[i][k]
            lam[i][k] = (D_arr[k + 1] * lam[i][k - 1] -
                         lam_kk1 * t) // D_arr[k]
            lam[i][k - 1] = (b_new * t + lam_kk1 * lam[i][k]) // D_arr[k + 1]
        D_arr[k] = b_new

    incremental_gs(0)
    k = 1
    k_max = 0
    while k < d:
        if k > k_max:
            k_max = k
            incremental_gs(k)
        red(k, k - 1)
        lhs = DELTA_DEN * (D_arr[k - 1] * D_arr[k + 1] +
                           lam[k][k - 1] ** 2)
        rhs = DELTA_NUM * D_arr[k] ** 2
        if lhs < rhs:
            swap_rows(k)
            k = max(1, k - 1)
        else:
            for l in range(k - 2, -1, -1):
                red(k, l)
            k += 1
    return B


def exact_gs(B):
    d = len(B)
    bstar = []
    norm2 = []
    mu = [[Fraction(0)] * d for _ in range(d)]
    size_ok = True
    lovasz_ok = True
    delta = Fraction(DELTA_NUM, DELTA_DEN)
    for i in range(d):
        v = [Fraction(x) for x in B[i]]
        for j in range(i):
            num = sum(Fraction(B[i][c]) * bstar[j][c] for c in range(d))
            m = num / norm2[j]
            mu[i][j] = m
            if abs(m) > Fraction(1, 2):
                size_ok = False
            for c in range(d):
                v[c] -= m * bstar[j][c]
        n2 = sum(x * x for x in v)
        if n2 <= 0:
            return mu, norm2, False, False
        bstar.append(v)
        norm2.append(n2)
        if i >= 1 and norm2[i] < (delta - mu[i][i - 1] ** 2) * norm2[i - 1]:
            lovasz_ok = False
    return mu, norm2, size_ok, lovasz_ok


def make_qary_lattice(rng):
    A = [[rng.randrange(0, Q) for _ in range(D - K)] for _ in range(K)]
    B = []
    for i in range(K):
        row = [0] * D
        row[i] = 1
        for j in range(D - K):
            row[K + j] = A[i][j]
        B.append(row)
    for j in range(D - K):
        row = [0] * D
        row[K + j] = Q
        B.append(row)
    return B, A


def qary_membership_ok(B, A):
    for v in B:
        for j in range(D - K):
            s = sum(v[i] * A[i][j] for i in range(K)) % Q
            if v[K + j] % Q != s:
                return False
    return True


def projected_gram(mu, norm2, j, b):
    """Exact Gram matrix of projected block basis B[j..j+b-1]."""
    G = [[Fraction(0)] * b for _ in range(b)]
    for i in range(b):
        for k in range(b):
            s = Fraction(0)
            for r in range(min(i, k) + 1):
                ui = 1 if r == i else mu[j + i][j + r]
                uk = 1 if r == k else mu[j + k][j + r]
                s += ui * uk * norm2[j + r]
            G[i][k] = s
    return G


def gs_from_gram(G):
    b = len(G)
    mu = [[Fraction(0)] * b for _ in range(b)]
    norm_b = [Fraction(0)] * b
    for i in range(b):
        for k in range(i):
            num = G[i][k]
            for r in range(k):
                num -= mu[i][r] * mu[k][r] * norm_b[r]
            mu[i][k] = num / norm_b[k]
        n2 = G[i][i]
        for r in range(i):
            n2 -= mu[i][r] * mu[i][r] * norm_b[r]
        if n2 <= 0:
            raise RuntimeError("nonpositive block GS norm")
        norm_b[i] = n2
    return mu, norm_b


def exact_svp_block_enum(mu_b, norm_b):
    """Exact Schnorr-Euchner enumeration in projected block.
    Finds a vector with projected norm squared strictly less than
    norm_b[0] (if one exists); returns (best_sq, coeffs) or (None, None)."""
    b = len(mu_b)
    best = [norm_b[0]]  # initial vector is e0 with norm norm_b[0]
    best_vec = [None]
    x = [0] * b
    nodes = [0]

    def rec(k, partial):
        nodes[0] += 1
        off = Fraction(0)
        for i in range(k + 1, b):
            if x[i]:
                off += x[i] * mu_b[i][k]
        rem = best[0] - partial
        if rem <= 0:
            return
        Bk = norm_b[k]
        ratio = rem / Bk
        rnum = ratio.numerator
        rden = ratio.denominator
        cnum = -off.numerator
        cden = off.denominator
        M = math.isqrt((cden * cden * rnum) // rden)
        lo = (cnum - M + cden - 1) // cden
        hi = (cnum + M) // cden
        if lo > hi:
            return
        xs = list(range(lo, hi + 1))
        xs.sort(key=lambda xx: abs(xx * cden - cnum))
        for xx in xs:
            y = Fraction(xx) + off
            add = Bk * y * y
            if partial + add >= best[0]:
                continue
            x[k] = xx
            if k == 0:
                if any(z != 0 for z in x):
                    nsq = partial + add
                    if nsq < best[0]:
                        best[0] = nsq
                        best_vec[0] = x[:]
            else:
                rec(k - 1, partial + add)
        x[k] = 0

    rec(b - 1, Fraction(0))
    return best_vec[0], best[0], nodes[0]


def xgcd(a, b):
    if a == 0 and b == 0:
        return 0, 1, 0
    sa = 1 if a >= 0 else -1
    sb = 1 if b >= 0 else -1
    aa, bb = abs(a), abs(b)
    old_r, r = aa, bb
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r:
        qq = old_r // r
        old_r, r = r, old_r - qq * r
        old_s, s = s, old_s - qq * s
        old_t, t = t, old_t - qq * t
    return old_r, old_s * sa, old_t * sb


def unimodular_with_first_row(x):
    """Return unimodular integer matrix U with first row x (primitive)."""
    b = len(x)
    v = list(x)
    W = [[1 if i == j else 0 for j in range(b)] for i in range(b)]
    g_all = 0
    for val in v:
        g_all = math.gcd(g_all, abs(val))
    if g_all != 1:
        raise RuntimeError("SVP coeff vector not primitive")
    for i in range(1, b):
        v0, vi = v[0], v[i]
        if vi == 0:
            continue
        g, a, bb = xgcd(v0, vi)
        if g == 0:
            continue
        c = -vi // g
        d = v0 // g
        # W <- W * L^{-1}, L=[[a,bb],[c,d]], det L = 1,
        # L^{-1}=[[d,-bb],[-c,a]]
        col0 = [W[r][0] for r in range(b)]
        coli = [W[r][i] for r in range(b)]
        for r in range(b):
            W[r][0] = d * col0[r] + (-c) * coli[r]
            W[r][i] = (-bb) * col0[r] + a * coli[r]
        v[0] = g
        v[i] = 0
    if v[0] != 1:
        raise RuntimeError("primitive reduction failed")
    U = [[W[r][c] for r in range(b)] for c in range(b)]
    if U[0] != x:
        raise RuntimeError("unimodular first row mismatch")
    return U


def det_int_small(M):
    """Bareiss determinant for small integer matrices."""
    n = len(M)
    A = [row[:] for row in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap = None
            for r in range(k + 1, n):
                if A[r][k] != 0:
                    swap = r
                    break
            if swap is None:
                return 0
            A[k], A[swap] = A[swap], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * pivot - A[i][k] * A[k][j]) // prev
        prev = pivot
    return sign * A[n - 1][n - 1]


def bkz6_two_tours(B_in):
    """Run exactly 2 tours of BKZ block size 6 with exact SVP."""
    B = integer_lll(B_in)
    insertions = 0
    block_checks = 0
    svp_nodes = 0
    for _tour in range(TOURS):
        # recompute exact GS lazily after modifications
        mu, norm2, size_ok, lovasz_ok = exact_gs(B)
        if not (size_ok and lovasz_ok):
            raise RuntimeError("LLL certificate failed inside BKZ")
        j = 0
        while j < D - 1:
            b = min(BLOCK_SIZE, D - j)
            if b <= 1:
                break
            block_checks += 1
            G = projected_gram(mu, norm2, j, b)
            mu_b, norm_b = gs_from_gram(G)
            coeffs, lam_sq, nodes = exact_svp_block_enum(mu_b, norm_b)
            svp_nodes += nodes
            if coeffs is not None and lam_sq < norm2[j]:
                U = unimodular_with_first_row(coeffs)
                det = det_int_small(U)
                if det not in (1, -1):
                    raise RuntimeError("non-unimodular insertion")
                block = B[j:j + b]
                new_block = []
                for r in range(b):
                    row = [0] * D
                    for k in range(b):
                        u = U[r][k]
                        if u:
                            bk = block[k]
                            for c in range(D):
                                row[c] += u * bk[c]
                    new_block.append(row)
                B[j:j + b] = new_block
                insertions += 1
                B = integer_lll(B)
                mu, norm2, size_ok, lovasz_ok = exact_gs(B)
                if not (size_ok and lovasz_ok):
                    raise RuntimeError("LLL cert failed after BKZ insertion")
            j += 1
    return B, insertions, block_checks, svp_nodes


def main():
    t0 = time.perf_counter()
    violations = 0
    # trial divide q
    d = 2
    q_ok = (Q == 65537)
    while d * d <= Q:
        if Q % d == 0:
            q_ok = False
            break
        d += 1
    if not q_ok:
        violations += 1

    b1_lll_sq_list = []
    b1_bkz_sq_list = []
    delta0_lll_list = []
    delta0_bkz_list = []
    strict_improve = 0
    all_le_ok = True
    all_lll_cert_ok = True
    all_bkz_cert_ok = True
    all_membership_ok = True
    total_insertions = 0
    total_blocks = 0
    total_nodes = 0
    print(
        "| # | b1_LLL^2 | b1_BKZ6^2 | strict | delta0_LLL | "
        "delta0_BKZ6 | insertions |",
        file=sys.stderr)
    print(
        "|---:|---:|---:|---|---:|---:|---:|",
        file=sys.stderr)

    for idx in range(N_LATTICES):
        rng = random.Random(SEED * 1000 + idx)
        B0, A = make_qary_lattice(rng)
        B_lll = integer_lll(B0)
        mu_l, norm2_l, size_l, lovasz_l = exact_gs(B_lll)
        lll_cert = size_l and lovasz_l and qary_membership_ok(B_lll, A)
        if not lll_cert:
            all_lll_cert_ok = False
            violations += 1
        B_bkz, insertions, block_checks, nodes = bkz6_two_tours(B0[:])
        mu_b, norm2_b, size_b, lovasz_b = exact_gs(B_bkz)
        bkz_cert = size_b and lovasz_b and qary_membership_ok(B_bkz, A)
        if not bkz_cert:
            all_bkz_cert_ok = False
            violations += 1
        l1_sq = sum(x * x for x in B_lll[0])
        l2_sq = sum(x * x for x in B_bkz[0])
        if l2_sq > l1_sq:
            all_le_ok = False
            violations += 1
        if l2_sq < l1_sq:
            strict_improve += 1
        b1_lll_sq_list.append(l1_sq)
        b1_bkz_sq_list.append(l2_sq)
        # delta_0 = (||b1|| / sqrt(q))^(1/d)
        d0_l = (math.sqrt(l1_sq) / math.sqrt(Q)) ** (1.0 / D)
        d0_b = (math.sqrt(l2_sq) / math.sqrt(Q)) ** (1.0 / D)
        delta0_lll_list.append(d0_l)
        delta0_bkz_list.append(d0_b)
        if not qary_membership_ok(B_lll, A):
            all_membership_ok = False
        total_insertions += insertions
        total_blocks += block_checks
        total_nodes += nodes
        out_update = None
        print(
            f"| {idx} | {l1_sq} | {l2_sq} | {l2_sq < l1_sq} | "
            f"{d0_l:.8f} | {d0_b:.8f} | {insertions} |",
            file=sys.stderr)

    mean_b1_lll = sum(b1_lll_sq_list) / N_LATTICES
    mean_b1_bkz = sum(b1_bkz_sq_list) / N_LATTICES
    mean_d0_lll = sum(delta0_lll_list) / N_LATTICES
    mean_d0_bkz = sum(delta0_bkz_list) / N_LATTICES
    strict_frac = strict_improve / N_LATTICES
    mean_delta0_lowered = (mean_d0_bkz < mean_d0_lll)

    hypothesis_ok = (
        violations == 0
        and all_le_ok
        and strict_frac >= 0.40
        and mean_delta0_lowered
        and all_lll_cert_ok and all_bkz_cert_ok
    )

    out = {
        "task": "T-9090",
        "seed": SEED,
        "q": Q,
        "q_prime_ok": q_ok,
        "dimension": D,
        "k": K,
        "n_lattices": N_LATTICES,
        "block_size": BLOCK_SIZE,
        "tours": TOURS,
        "delta": "99/100",
        "all_b1_bkz_le_lll_ok": all_le_ok,
        "strict_improvement_count": strict_improve,
        "strict_improvement_fraction": round(strict_frac, 6),
        "strict_improvement_ge_40pct_ok": strict_frac >= 0.40,
        "mean_b1_lll_sq": round(mean_b1_lll, 6),
        "mean_b1_bkz6_sq": round(mean_b1_bkz, 6),
        "mean_delta0_lll": round(mean_d0_lll, 8),
        "mean_delta0_bkz6": round(mean_d0_bkz, 8),
        "mean_delta0_lll_sq": round(mean_d0_lll * mean_d0_lll, 12),
        "mean_delta0_bkz6_sq": round(mean_d0_bkz * mean_d0_bkz, 12),
        "mean_delta0_lowered_ok": mean_delta0_lowered,
        "all_lll_certified_ok": all_lll_cert_ok,
        "all_bkz_certified_ok": all_bkz_cert_ok,
        "all_qary_membership_ok": all_membership_ok,
        "total_insertions": total_insertions,
        "total_block_checks": total_blocks,
        "total_svp_nodes": total_nodes,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "computation_ok": (
            violations == 0 and all_lll_cert_ok and all_bkz_cert_ok
            and all_membership_ok
        ),
        "hypothesis_verdict": "verified" if hypothesis_ok else "falsified",
        "ok": hypothesis_ok,
    }
    for idx in range(N_LATTICES):
        out[f"l{idx}_lll_b1_sq"] = b1_lll_sq_list[idx]
        out[f"l{idx}_bkz_b1_sq"] = b1_bkz_sq_list[idx]
        out[f"l{idx}_strict"] = b1_bkz_sq_list[idx] < b1_lll_sq_list[idx]
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9090 in {elapsed:.3f}s; strict={strict_improve}/"
        f"{N_LATTICES}, mean_b1_LLL={math.sqrt(mean_b1_lll):.6f}, "
        f"mean_b1_BKZ6={math.sqrt(mean_b1_bkz):.6f}, "
        f"mean_delta0_LLL={mean_d0_lll:.8f}, "
        f"mean_delta0_BKZ6={mean_d0_bkz:.8f}, "
        f"insertions={total_insertions}, blocks={total_blocks}, "
        f"svp_nodes={total_nodes}, verdict={out['hypothesis_verdict']}, "
        f"violations={violations}", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if hypothesis_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
