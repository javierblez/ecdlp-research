#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8867:
Exact integer LLL (delta = 99/100) root-Hermite factor delta_0 across 80
random q-ary lattices (q = 65537, k = floor(d/2), det = q^(d-k)) in dimensions
d in {10, 15, 20, 25} (20 lattices per dimension).

Algorithm:
  - Exact integer LLL (Cohen Algorithm 2.6.7 / de Weger 1987), maintaining
    exact integer Gram-determinants D_i and scaled Gram-Schmidt numerators
    lam[i][j] with zero floating-point rounding.
  - Independent post-reduction certification on 100% of reduced bases (80/80):
      (1) exact q-ary lattice membership of every reduced row;
      (2) exact integer Bareiss Gram determinant det(B B^T) == q^(2*(d-k));
      (3) independent exact-Fraction Gram-Schmidt check of size-reduction
          |mu_{i,j}| <= 1/2 and Lovasz condition (delta = 99/100).

Emits flat, timing-free ECDLP_RESULT_JSON to stdout; summary table to stderr.
"""
from fractions import Fraction
import json
import math
import random
import sys
import time

Q = 65537
DIMS = (10, 15, 20, 25)
LATTICES_PER_DIM = 20
SEED = 8867
DELTA_NUM = 99
DELTA_DEN = 100
GAMA_NGUYEN_DELTA0 = 1.0219


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def nearest_int_div(num, den):
    """Exact nearest integer to num / den (den > 0), ties rounded half-up."""
    # round(num/den) = floor((2*num + den) / (2*den))
    return (2 * num + den) // (2 * den)


def bareiss_det(mat):
    """Exact integer determinant of an n x n integer matrix via Bareiss algorithm."""
    n = len(mat)
    M = [row[:] for row in mat]
    prev_pivot = 1
    sign = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            swap_idx = None
            for r in range(k + 1, n):
                if M[r][k] != 0:
                    swap_idx = r
                    break
            if swap_idx is None:
                return 0
            M[k], M[swap_idx] = M[swap_idx], M[k]
            sign = -sign
        piv = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * piv - M[i][k] * M[k][j]) // prev_pivot
            M[i][k] = 0
        prev_pivot = piv
    return sign * M[n - 1][n - 1]


def integer_lll(basis, delta_num=DELTA_NUM, delta_den=DELTA_DEN):
    """Exact integer LLL (Cohen Algorithm 2.6.7) on row basis B (d x d integers).
    Invariant: D[i] = det(Gram(b_0..b_{i-1})) for i = 0..d (D[0] = 1),
               lam[i][j] = D[j+1] * mu_{i, j} for 0 <= j < i.
    Returns reduced row basis B.
    """
    d = len(basis)
    B = [row[:] for row in basis]
    D = [1] * (d + 1)
    lam = [[0] * d for _ in range(d)]

    def incremental_gs(k):
        """Compute lam[k][0..k-1] and D[k+1] from B[0..k] and existing lam[0..k-1], D[0..k]."""
        for j in range(k + 1):
            u = dot(B[k], B[j])
            for i in range(j):
                u = (D[i + 1] * u - lam[k][i] * lam[j][i]) // D[i]
            if j < k:
                lam[k][j] = u
            else:
                D[k + 1] = u

    def red(k, l):
        """Size-reduce row k against row l (l < k)."""
        if 2 * abs(lam[k][l]) <= D[l + 1]:
            return
        q_int = nearest_int_div(lam[k][l], D[l + 1])
        bk = B[k]
        bl = B[l]
        for idx in range(d):
            bk[idx] -= q_int * bl[idx]
        lam[k][l] -= q_int * D[l + 1]
        for i in range(l):
            lam[k][i] -= q_int * lam[l][i]

    def swap_rows(k):
        """Swap rows k and k-1 and update D[k] and lam exactly (Cohen Alg 2.6.7)."""
        B[k], B[k - 1] = B[k - 1], B[k]
        for j in range(k - 1):
            lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
        lam_kk1 = lam[k][k - 1]
        B_new = (D[k - 1] * D[k + 1] + lam_kk1 * lam_kk1) // D[k]
        for i in range(k + 1, k_max + 1):
            t = lam[i][k]
            lam[i][k] = (D[k + 1] * lam[i][k - 1] - lam_kk1 * t) // D[k]
            lam[i][k - 1] = (B_new * t + lam_kk1 * lam[i][k]) // D[k + 1]
        D[k] = B_new

    incremental_gs(0)
    k = 1
    k_max = 0
    while k < d:
        if k > k_max:
            k_max = k
            incremental_gs(k)
        red(k, k - 1)
        # Lovasz condition: delta_den * (D[k-1]*D[k+1] + lam[k][k-1]^2) < delta_num * D[k]^2
        lhs = delta_den * (D[k - 1] * D[k + 1] + lam[k][k - 1] * lam[k][k - 1])
        rhs = delta_num * D[k] * D[k]
        if lhs < rhs:
            swap_rows(k)
            k = max(1, k - 1)
        else:
            for l in range(k - 2, -1, -1):
                red(k, l)
            k += 1
    return B


def verify_lll_exact_fraction(B, delta=Fraction(DELTA_NUM, DELTA_DEN)):
    """Independent exact-Fraction Gram-Schmidt check of size-reduction and Lovasz."""
    d = len(B)
    b_star = []
    norm2 = []
    mu = [[Fraction(0)] * d for _ in range(d)]
    size_ok = True
    lovasz_ok = True

    for i in range(d):
        v = [Fraction(x) for x in B[i]]
        for j in range(i):
            num = sum(Fraction(B[i][c]) * b_star[j][c] for c in range(d))
            m = num / norm2[j]
            mu[i][j] = m
            if abs(m) > Fraction(1, 2):
                size_ok = False
            for c in range(d):
                v[c] -= m * b_star[j][c]
        n2 = sum(x * x for x in v)
        if n2 <= 0:
            return False, False
        b_star.append(v)
        norm2.append(n2)
        if i >= 1:
            if norm2[i] < (delta - mu[i][i - 1] * mu[i][i - 1]) * norm2[i - 1]:
                lovasz_ok = False
    return size_ok, lovasz_ok


def make_qary_hnf(d, rng):
    """Build d x d row HNF basis of a random q-ary lattice with k = floor(d/2),
    det = q^(d - k):
      B = [ I_k   A     ]
          [ 0     q I_m ]
    where m = d - k and A in {0..q-1}^{k x m} is uniform random.
    """
    k = d // 2
    m = d - k
    A = [[rng.randrange(0, Q) for _ in range(m)] for _ in range(k)]
    B = []
    for i in range(k):
        row = [0] * d
        row[i] = 1
        for j in range(m):
            row[k + j] = A[i][j]
        B.append(row)
    for j in range(m):
        row = [0] * d
        row[k + j] = Q
        B.append(row)
    return B, A, k, m


def check_qary_membership(B_red, A, k, m):
    """Verify every row v of B_red lies in the q-ary lattice:
    v[k + j] == sum_{i=0}^{k-1} v[i] * A[i][j] (mod Q) for all j = 0..m-1.
    """
    for v in B_red:
        for j in range(m):
            s = sum(v[i] * A[i][j] for i in range(k)) % Q
            if v[k + j] % Q != s:
                return False
    return True


def main():
    t0 = time.perf_counter()
    violations = 0

    q_prime_ok = all(Q % d != 0 for d in range(2, math.isqrt(Q) + 1))
    if not q_prime_ok:
        violations += 1

    out = {
        "task": "T-8867",
        "seed": SEED,
        "q": Q,
        "q_prime_ok": q_prime_ok,
        "lll_delta": 0.99,
        "lattices_per_dim": LATTICES_PER_DIM,
        "total_lattices": len(DIMS) * LATTICES_PER_DIM,
        "gama_nguyen_ref": GAMA_NGUYEN_DELTA0,
        "no_ecdlp_security_claim": True,
    }

    total_lovasz_ok = 0
    total_size_ok = 0
    total_member_ok = 0
    total_det_ok = 0
    dims_in_band = 0

    print(
        "| d | k | det=q^(d-k) | mean delta_0 | SE | min delta_0 | max delta_0 | "
        "vs 1.0219 | worst-case (4/3)^((d-1)/(4d)) | Lovasz | in [1.005,1.030] |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|", file=sys.stderr)

    for d in DIMS:
        rng = random.Random(SEED * 100 + d)
        k = d // 2
        m = d - k
        expected_gram_det = Q ** (2 * m)
        det_root_1_over_d = Q ** (m / d)
        worst_case_delta0 = (4.0 / 3.0) ** ((d - 1) / (4.0 * d))
        gh_ratio = (math.gamma(d / 2.0 + 1.0) ** (1.0 / d)) / math.sqrt(math.pi)
        gh_delta0 = gh_ratio ** (1.0 / d)

        delta0_vals = []
        b1_norms = []
        dim_lovasz_ok = 0
        dim_size_ok = 0
        dim_member_ok = 0
        dim_det_ok = 0

        for _ in range(LATTICES_PER_DIM):
            B_init, A, k_val, m_val = make_qary_hnf(d, rng)
            B_red = integer_lll(B_init)

            # 1. Exact membership in q-ary lattice
            mem_ok = check_qary_membership(B_red, A, k_val, m_val)
            # 2. Exact Gram determinant == q^(2*(d-k))
            G_mat = [[dot(B_red[i], B_red[j]) for j in range(d)] for i in range(d)]
            gdet_ok = (bareiss_det(G_mat) == expected_gram_det)
            # 3. Independent exact-Fraction Gram-Schmidt size-reduction & Lovasz check
            s_ok, l_ok = verify_lll_exact_fraction(B_red)

            if mem_ok:
                dim_member_ok += 1
                total_member_ok += 1
            else:
                violations += 1
            if gdet_ok:
                dim_det_ok += 1
                total_det_ok += 1
            else:
                violations += 1
            if s_ok:
                dim_size_ok += 1
                total_size_ok += 1
            else:
                violations += 1
            if l_ok:
                dim_lovasz_ok += 1
                total_lovasz_ok += 1
            else:
                violations += 1

            # Shortest reduced basis vector b_1 (first row of LLL-reduced basis)
            b1_norm = math.sqrt(dot(B_red[0], B_red[0]))
            d0 = (b1_norm / det_root_1_over_d) ** (1.0 / d)
            delta0_vals.append(d0)
            b1_norms.append(b1_norm)

        mean_d0 = sum(delta0_vals) / len(delta0_vals)
        min_d0 = min(delta0_vals)
        max_d0 = max(delta0_vals)
        var_d0 = sum((x - mean_d0) ** 2 for x in delta0_vals) / (len(delta0_vals) - 1)
        se_d0 = math.sqrt(var_d0 / len(delta0_vals))
        in_band = (1.005 <= mean_d0 <= 1.030)
        if in_band:
            dims_in_band += 1

        out[f"d{d}_k"] = k
        out[f"d{d}_det_exp"] = m
        out[f"d{d}_mean_delta0"] = round(mean_d0, 6)
        out[f"d{d}_se_delta0"] = round(se_d0, 6)
        out[f"d{d}_min_delta0"] = round(min_d0, 6)
        out[f"d{d}_max_delta0"] = round(max_d0, 6)
        out[f"d{d}_diff_vs_10219"] = round(mean_d0 - GAMA_NGUYEN_DELTA0, 6)
        out[f"d{d}_gh_delta0"] = round(gh_delta0, 6)
        out[f"d{d}_worst_case_bound"] = round(worst_case_delta0, 6)
        out[f"d{d}_lt_1005_count"] = sum(1 for x in delta0_vals if x < 1.005)
        out[f"d{d}_mean_b1_norm"] = round(sum(b1_norms) / len(b1_norms), 4)
        out[f"d{d}_lovasz_ok"] = dim_lovasz_ok
        out[f"d{d}_size_ok"] = dim_size_ok
        out[f"d{d}_member_ok"] = dim_member_ok
        out[f"d{d}_det_ok"] = dim_det_ok
        out[f"d{d}_in_band_1005_1030"] = in_band

        print(
            f"| {d} | {k} | q^{m} | {mean_d0:.6f} | {se_d0:.6f} | {min_d0:.6f} | {max_d0:.6f} | "
            f"{mean_d0 - GAMA_NGUYEN_DELTA0:+.6f} | {worst_case_delta0:.6f} | "
            f"{dim_lovasz_ok}/{LATTICES_PER_DIM} | {in_band} |",
            file=sys.stderr,
        )

    all_cert_ok = (
        total_lovasz_ok == 80
        and total_size_ok == 80
        and total_member_ok == 80
        and total_det_ok == 80
    )
    hypothesis_holds = all_cert_ok and (dims_in_band == len(DIMS))

    out.update({
        "total_lovasz_ok": total_lovasz_ok,
        "total_size_ok": total_size_ok,
        "total_member_ok": total_member_ok,
        "total_det_ok": total_det_ok,
        "dims_in_band_count": dims_in_band,
        "all_dims_in_band": (dims_in_band == len(DIMS)),
        "all_certified_ok": all_cert_ok,
        "hypothesis_verdict": "verified" if hypothesis_holds else "falsified",
        "violations": violations,
        "ok": all_cert_ok and violations == 0,
    })

    elapsed = time.perf_counter() - t0
    print(
        f"\nCompleted T-8867 in {elapsed:.3f}s | dims in [1.005,1.030]: {dims_in_band}/4 | "
        f"Lovasz: {total_lovasz_ok}/80 | Verdict: {out['hypothesis_verdict']} | Violations: {violations}",
        file=sys.stderr,
    )
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
